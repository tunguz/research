#!/usr/bin/env python3
"""Offline pure-DRUP -> backward-trimmed LRAT (hinted RUP) compiler.

Takes a 1-indexed list of base clauses and a DRUP proof emitted by Glucose42
(or plain CaDiCaL with inprocessing disabled), verifies every addition via
2-watched-literal unit propagation, extracts exact minimal antecedent clause IDs,
backward-trims unused derived clauses, and outputs compact `[[lits, hints], ...]`.

Also reports `used_base_ids` (1-indexed subset of base_clauses actually referenced
in the trimmed proof), allowing lazy lemmas not needed for UNSAT to be pruned
before writing the final certificate!
"""
from collections import defaultdict


def compile_drup_to_lrat(base_clauses, drup_lines, verbose=False):
    """Compile DRUP proof lines (strings like '1 -2 0' or 'd 1 -2 0') into trimmed LRAT.

    Returns dict:
      - 'steps': list of [clause_lits, hint_ids] using 1-indexed IDs (1..len(base_clauses)
        for base clauses, len(base_clauses)+1.. for derived clauses)
      - 'used_base_ids': sorted list of 1-indexed base clause IDs used in the trimmed proof
      - 'raw_adds': total add lines processed before empty clause
      - 'trimmed_adds': number of surviving derived clauses in 'steps'
    """
    M = len(base_clauses)
    clauses = [None]       # cid -> list of unique ints (or None if deleted)
    active = [False]
    watches = defaultdict(list)   # lit -> list of cids watching lit
    units = []                    # list of (cid, lit) for active unit clauses
    key_to_cids = defaultdict(list)
    empty_cid = None

    max_var = 0
    for c in base_clauses:
        for l in c:
            al = abs(l)
            if al > max_var:
                max_var = al

    def dedup_and_check_taut(lits):
        seen = set()
        out = []
        for l in lits:
            if -l in seen:
                return None  # tautology
            if l not in seen:
                seen.add(l)
                out.append(l)
        return out

    def add_clause_internal(raw_lits):
        nonlocal max_var, empty_cid
        c = dedup_and_check_taut(raw_lits)
        cid = len(clauses)
        if c is None:
            # Keep placeholder so 1-indexed base clause IDs never shift!
            clauses.append(None)
            active.append(False)
            return cid
        for l in c:
            al = abs(l)
            if al > max_var:
                max_var = al
        clauses.append(c)
        active.append(True)
        if len(c) == 0:
            if empty_cid is None:
                empty_cid = cid
        elif len(c) == 1:
            units.append((cid, c[0]))
        else:
            watches[c[0]].append(cid)
            watches[c[1]].append(cid)
        key_to_cids[frozenset(c)].append(cid)
        return cid

    def del_clause_internal(raw_lits):
        c = dedup_and_check_taut(raw_lits)
        if c is None:
            return
        key = frozenset(c)
        lst = key_to_cids.get(key)
        if lst:
            cid = lst.pop()
            active[cid] = False
            if not lst:
                del key_to_cids[key]

    for c in base_clauses:
        add_clause_internal(c)

    # Pre-scan max_var in proof
    parsed = []
    for ln in drup_lines:
        ln = ln.strip()
        if not ln:
            continue
        is_del = ln.startswith('d ')
        toks = ln[2:].split() if is_del else ln.split()
        lits = []
        for tk in toks:
            v = int(tk)
            if v == 0:
                break
            lits.append(v)
            av = abs(v)
            if av > max_var:
                max_var = av
        parsed.append((is_del, lits))

    # Propagation state arrays (indexed by var 1..max_var)
    val = [0] * (max_var + 1)      # +1 True, -1 False, 0 unassigned
    reason = [0] * (max_var + 1)   # 0 = decision, >0 = antecedent cid

    def lit_val(l):
        return val[l] if l > 0 else -val[-l]

    def set_lit(l, rcid, trail):
        if l > 0:
            val[l] = 1
            reason[l] = rcid
        else:
            val[-l] = -1
            reason[-l] = rcid
        trail.append(l)

    def prove_rup(C):
        """Derive C by unit propagation and return minimal forward antecedent hint list."""
        trail = []
        conflict_cid = 0

        try:
            # 1. Assume negation of every literal in C
            for l in C:
                nl = -l
                lv = lit_val(nl)
                if lv == 0:
                    set_lit(nl, 0, trail)
                elif lv == -1:
                    # Tautology (handled before calling)
                    return None

            # 2. Seed all active unit clauses
            # Compact deleted units periodically
            if len(units) > 256:
                units[:] = [(uc, ul) for uc, ul in units if active[uc]]
            for uc, ul in units:
                if not active[uc]:
                    continue
                lv = lit_val(ul)
                if lv == -1:
                    conflict_cid = uc
                    break
                elif lv == 0:
                    set_lit(ul, uc, trail)

            # 3. 2-watched-literal BCP
            q = 0
            while conflict_cid == 0 and q < len(trail):
                p = trail[q]
                q += 1
                false_lit = -p
                wl = watches.get(false_lit)
                if not wl:
                    continue
                keep = 0
                i = 0
                nwl = len(wl)
                while i < nwl:
                    cid = wl[i]
                    i += 1
                    if not active[cid]:
                        continue
                    cl = clauses[cid]
                    # Ensure cl[1] == false_lit
                    if cl[0] == false_lit:
                        cl[0], cl[1] = cl[1], cl[0]
                    first = cl[0]
                    fv = lit_val(first)
                    if fv == 1:
                        wl[keep] = cid
                        keep += 1
                        continue
                    # Search replacement watch in cl[2:]
                    found_rep = False
                    for k in range(2, len(cl)):
                        lk = cl[k]
                        if lit_val(lk) != -1:
                            cl[1], cl[k] = lk, false_lit
                            watches[lk].append(cid)
                            found_rep = True
                            break
                    if found_rep:
                        continue
                    # No replacement watch: keep watching false_lit
                    wl[keep] = cid
                    keep += 1
                    if fv == 0:
                        set_lit(first, cid, trail)
                    else:
                        # Conflict! Copy remaining watches unchanged
                        conflict_cid = cid
                        while i < nwl:
                            wl[keep] = wl[i]
                            keep += 1
                            i += 1
                        break
                del wl[keep:]

            if conflict_cid == 0:
                raise RuntimeError(f"Clause is NOT RUP (len={len(C)}): {C[:10]}")

            # 4. Backward trace ONLY needed antecedent clauses along trail
            needed_vars = set()
            for l in clauses[conflict_cid]:
                av = abs(l)
                if reason[av] != 0:
                    needed_vars.add(av)
            rev_hints = [conflict_cid]
            for idx in range(len(trail) - 1, -1, -1):
                p = trail[idx]
                ap = abs(p)
                if ap in needed_vars:
                    needed_vars.remove(ap)
                    rc = reason[ap]
                    rev_hints.append(rc)
                    for l in clauses[rc]:
                        al = abs(l)
                        if al != ap and reason[al] != 0:
                            needed_vars.add(al)
            rev_hints.reverse()
            return rev_hints
        finally:
            for p in trail:
                ap = abs(p)
                val[ap] = 0
                reason[ap] = 0

    derived_lits = {}
    hints_map = {}
    raw_adds = 0
    root_cid = empty_cid

    if root_cid is not None:
        # Base CNF already contained empty clause
        return {
            'steps': [[[], [root_cid]]],
            'used_base_ids': [root_cid],
            'raw_adds': 0,
            'trimmed_adds': 1,
        }

    # Check if base CNF is ALREADY unit-propagation UNSAT (Glucose42 emits empty proof!)
    if not parsed:
        hints = prove_rup([])
        return {
            'steps': [[[], hints]],
            'used_base_ids': sorted(set(hints)),
            'raw_adds': 0,
            'trimmed_adds': 1,
        }

    for is_del, lits in parsed:
        if is_del:
            del_clause_internal(lits)
            continue
        c = dedup_and_check_taut(lits)
        if c is None:
            continue
        raw_adds += 1
        hints = prove_rup(c)
        cid = add_clause_internal(c)
        derived_lits[cid] = list(c)
        hints_map[cid] = hints
        if len(c) == 0:
            root_cid = cid
            break

    if root_cid is None:
        # Solver ended without explicit '0' line; prove [] from current DB
        hints = prove_rup([])
        cid = add_clause_internal([])
        derived_lits[cid] = []
        hints_map[cid] = hints
        root_cid = cid

    # Backward trim from root_cid
    needed = set()
    stack = [root_cid]
    used_base = set()
    while stack:
        cid = stack.pop()
        if cid in needed:
            continue
        needed.add(cid)
        if cid <= M:
            used_base.add(cid)
        else:
            for h in hints_map[cid]:
                if h not in needed:
                    stack.append(h)

    kept_derived = sorted(cid for cid in needed if cid > M)
    id_map = {cid: M + 1 + i for i, cid in enumerate(kept_derived)}

    steps = []
    for cid in kept_derived:
        remapped_hints = [h if h <= M else id_map[h] for h in hints_map[cid]]
        steps.append([derived_lits[cid], remapped_hints])

    if verbose:
        print(f"  [LRAT] raw_adds={raw_adds} -> trimmed={len(steps)} "
              f"(used_base={len(used_base)}/{M})", flush=True)

    return {
        'steps': steps,
        'used_base_ids': sorted(used_base),
        'raw_adds': raw_adds,
        'trimmed_adds': len(steps),
    }


def prune_unused_lemmas(num_fixed_base, lemmas, lrat_dict):
    """Drop lemmas never referenced by lrat_dict['used_base_ids'] and remap all hint IDs."""
    F = num_fixed_base
    L = len(lemmas)
    used_set = set(lrat_dict['used_base_ids'])
    kept_idx = [i for i in range(L) if (F + 1 + i) in used_set]
    kept_lemmas = [lemmas[i] for i in kept_idx]
    F_new_base = F + len(kept_lemmas)
    lem_map = {F + 1 + old_i: F + 1 + new_i for new_i, old_i in enumerate(kept_idx)}
    old_base_tot = F + L
    new_steps = []
    for cl, hs in lrat_dict['steps']:
        nhs = []
        for h in hs:
            if h <= F:
                nhs.append(h)
            elif h <= old_base_tot:
                nhs.append(lem_map[h])
            else:
                nhs.append(F_new_base + (h - old_base_tot))
        new_steps.append([cl, nhs])
    return kept_lemmas, new_steps
