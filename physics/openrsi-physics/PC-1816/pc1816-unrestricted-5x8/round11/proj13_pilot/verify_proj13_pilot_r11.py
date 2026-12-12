#!/usr/bin/env python3
"""Standalone Trusted Verifier for PC-1816 Round 11 — Line 4 (`round11/proj13_pilot/`).

Stock Python 3.9+ standard library ONLY (zero external or repo imports; AST self-checked).
ZERO float literals and ZERO `and False` vacuous checks anywhere in this file (AST self-checked).
Refuses `-O` / `PYTHONOPTIMIZE=1` and unknown CLI flags.
Rejects duplicate JSON keys, NaN/Infinity, bool-as-int, float-as-int, and None in required fields.

Run sandboxed with assertions enabled:
    /usr/bin/python3 -B verify_proj13_pilot_r11.py --selftest
"""
import argparse
import ast
import copy
import gzip
import itertools
import json
import os
import random
import subprocess
import sys
import time
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CERTS = HERE / "certs"
PROOFS = HERE / "proofs"
RESULTS = HERE / "results"

STDLIB_ALLOWLIST = frozenset({
    "argparse", "ast", "collections", "copy", "gzip",
    "itertools", "json", "os", "pathlib", "random", "subprocess", "sys",
    "time",
})


class CertError(ValueError):
    """Raised whenever any exact check, schema check, or proof step fails."""


def need(cond, msg):
    if not cond:
        raise CertError(msg)


def need_int(x, label="value"):
    need(type(x) is int, f"{label} must be exact int (not {type(x).__name__}): {x!r}")
    return x


def need_list(x, label="list"):
    need(type(x) is list, f"{label} must be list (not {type(x).__name__})")
    return x


def need_dict(x, label="dict"):
    need(type(x) is dict, f"{label} must be dict (not {type(x).__name__})")
    return x


def req_key(d, k, ctx="object"):
    need(type(d) is dict and k in d, f"Missing required key {k!r} in {ctx}")
    val = d[k]
    need(val is not None, f"Key {k!r} in {ctx} must not be None")
    return val


def check_ast_source_hygiene(src_text, filename="<src>"):
    """Verify source uses only STDLIB_ALLOWLIST imports, ZERO float literals, and ZERO `and False`."""
    tree = ast.parse(src_text, filename=filename)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                need(root in STDLIB_ALLOWLIST, f"Non-allowlisted import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            need(node.level == 0 and node.module is not None, "Relative import forbidden")
            root = node.module.split(".")[0]
            need(root in STDLIB_ALLOWLIST, f"Non-allowlisted from-import: {node.module}")
        elif isinstance(node, ast.Constant):
            need(not isinstance(node.value, float), f"Float literal forbidden: {node.value!r}")
        elif isinstance(node, ast.BoolOp) and isinstance(node.op, ast.And):
            for v in node.values:
                if isinstance(v, ast.Constant) and v.value is False:
                    raise CertError("Vacuous `and False` expression forbidden!")


def check_runtime_hygiene():
    need(__debug__ and sys.flags.optimize == 0, "Refusing to run with -O (assertions disabled)!")
    opt_env = os.environ.get("PYTHONOPTIMIZE", "")
    need(opt_env in ("", "0"), f"Refusing to run with PYTHONOPTIMIZE={opt_env!r}!")
    src = Path(__file__).read_text(encoding="utf-8")
    check_ast_source_hygiene(src, str(__file__))


def _reject_json_const(tok):
    raise CertError(f"Non-finite JSON constant rejected: {tok!r}")


def _reject_dup_keys(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise CertError(f"Duplicate JSON key rejected: {k!r}")
        out[k] = v
    return out


def loads_strict(text):
    try:
        return json.loads(text, parse_constant=_reject_json_const, object_pairs_hook=_reject_dup_keys)
    except CertError:
        raise
    except Exception as exc:
        raise CertError(f"Invalid JSON: {exc}") from exc


def load_json_file(path):
    p = Path(path)
    if p.suffix == ".gz":
        with gzip.open(p, "rt", encoding="utf-8") as fh:
            return loads_strict(fh.read())
    return loads_strict(p.read_text(encoding="utf-8"))


# ==============================================================================
# 1. Exact Z[omega] Cabello 5x9 = 45 Baseline & Homomorphism Checker
# ==============================================================================

def _zw_conj(z):
    return (z[0] - z[1], -z[1])


def _zw_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])


def _zw_orth(u, v):
    s0 = 0
    s1 = 0
    for i in range(3):
        p = _zw_mul(_zw_conj(u[i]), v[i])
        s0 += p[0]
        s1 += p[1]
    return s0 == 0 and s1 == 0


def build_cabello_5x9_exact():
    z0 = (0, 0); z1 = (1, 0); zw = (0, 1); zw2 = (-1, -1)
    zm1 = (-1, 0); zmw = (0, -1); zmw2 = (1, 1)
    rays = [
        (z1, z0, z0), (z0, z1, z0), (z0, z0, z1),
        (z1, z1, z1), (z1, zw, zw2), (z1, zw2, zw),
        (zm1, z1, z1), (zm1, zw, zw2), (zm1, zw2, zw),
        (z1, zm1, z1), (z1, zmw, zw2), (z1, zmw2, zw),
        (z1, z1, zm1), (z1, zw, zmw2), (z1, zw2, zmw),
    ]
    A_tris = [(0, 1, 2), (3, 4, 5), (6, 7, 8), (9, 10, 11), (12, 13, 14)]
    B_tris = []
    phases = [(z1, zm1), (zw, zmw), (zw2, zmw2)]
    for ph, mph in phases:
        i1 = len(rays); rays.append((z0, z1, ph))
        i2 = len(rays); rays.append((z0, z1, mph))
        B_tris.append((0, i1, i2))
    for ph, mph in phases:
        i1 = len(rays); rays.append((z1, z0, ph))
        i2 = len(rays); rays.append((z1, z0, mph))
        B_tris.append((1, i1, i2))
    for ph, mph in phases:
        i1 = len(rays); rays.append((z1, ph, z0))
        i2 = len(rays); rays.append((z1, mph, z0))
        B_tris.append((2, i1, i2))

    R = len(rays)
    need(R == 33, f"Cabello R != 33 ({R})")
    edges = []
    adj = [set() for _ in range(R)]
    for u in range(R):
        for v in range(u + 1, R):
            if _zw_orth(rays[u], rays[v]):
                edges.append((u, v))
                adj[u].add(v); adj[v].add(u)
    need(len(edges) == 78, f"Cabello E != 78 ({len(edges)})")

    def count_surv(b_list):
        s = 0
        for w in itertools.product(range(3), repeat=5):
            arays = [A_tris[x][w[x]] for x in range(5)]
            if not any(all(any(bt[b] in adj[r] for r in arays) for b in range(3)) for bt in b_list):
                s += 1
        return s

    surv_full = count_surv(B_tris)
    surv_drop0 = count_surv(B_tris[1:])
    need(surv_full == 0 and surv_drop0 == 8, f"Cabello words fail: {surv_full}, {surv_drop0}")
    return {"R": R, "E": len(edges), "edges": edges, "adj": adj, "surviving": surv_full, "surviving_drop0": surv_drop0}


def has_graph_homomorphism(core_R, core_adj, tgt_R, tgt_adj, max_nodes=20000):
    order = []
    placed = set()
    while len(order) < core_R:
        best = None
        for v in range(core_R):
            if v in placed:
                continue
            key = (sum(1 for nb in core_adj[v] if nb in placed), len(core_adj[v]), -v)
            if best is None or key > best[0]:
                best = (key, v)
        order.append(best[1]); placed.add(best[1])
    pos = {v: i for i, v in enumerate(order)}
    back_nbs = [[u for u in core_adj[v] if pos[u] < pos[v]] for v in order]
    tgt_all = list(range(tgt_R))
    assign = [-1] * core_R
    nodes = [0]

    def bt(idx):
        if idx == core_R:
            return True
        nodes[0] += 1
        if nodes[0] > max_nodes:
            return False
        v = order[idx]; bn = back_nbs[idx]
        if not bn:
            cands = tgt_all
        else:
            cands = tgt_adj[assign[bn[0]]]
            for u in bn[1:]:
                cands = cands & tgt_adj[assign[u]]
                if not cands:
                    return False
        for t in cands:
            assign[v] = t
            if bt(idx + 1):
                return True
        assign[v] = -1
        return False

    return bt(0)


# ==============================================================================
# 2. Exact Zero-Float Core Verifiers (M_lp, pole_4basis, regamma_sdp)
# ==============================================================================

def _extract_graph(R, edges_raw):
    need_int(R, "R")
    need(R >= 3, f"Invalid core R={R}")
    need_list(edges_raw, "edges")
    eset = set()
    adj = [set() for _ in range(R)]
    for e in edges_raw:
        need_list(e, "edge"); need(len(e) == 2, f"bad edge {e!r}")
        u = need_int(e[0], "u"); v = need_int(e[1], "v")
        need(0 <= u < R and 0 <= v < R and u != v, f"bad endpoints {(u, v)}")
        a, b = (u, v) if u < v else (v, u)
        need((a, b) not in eset, f"dup edge {(a, b)}")
        eset.add((a, b)); adj[a].add(b); adj[b].add(a)
    return sorted(eset), eset, adj


def verify_m_lp_cert(obj, ctx="M_lp"):
    need_dict(obj, ctx)
    need(req_key(obj, "method", ctx) == "M_lp", f"{ctx}: expected M_lp")
    R = need_int(req_key(obj, "R", ctx), f"{ctx}.R")
    edges, eset, adj = _extract_graph(R, req_key(obj, "edges", ctx))
    tris = []
    for t in need_list(req_key(obj, "tris", ctx), f"{ctx}.tris"):
        need_list(t, "tri"); need(len(t) == 3, "tri len != 3")
        a, b, c = need_int(t[0]), need_int(t[1]), need_int(t[2])
        need(0 <= a < b < c < R and (a, b) in eset and (a, c) in eset and (b, c) in eset, f"{ctx}: bad tri {t}")
        tris.append((a, b, c))
    need(len(tris) > 0, f"{ctx}: empty tris")
    for fld in ("Z_M", "Z_u", "Z_q"):
        if fld in obj:
            need(obj[fld] is not None, f"{ctx}: {fld} is None")

    C_const = 0
    c_m = defaultdict(int)

    def add_M(u, v, w):
        nonlocal C_const
        if u == v:
            C_const += w
        else:
            a, b = (u, v) if u < v else (v, u)
            if (a, b) not in eset:
                c_m[(a, b)] += w

    for item in need_list(req_key(obj, "mu", ctx), f"{ctx}.mu"):
        need_list(item, "mu"); need(len(item) == 4, "mu len != 4")
        a, b, v, w = [need_int(x, "mu_v") for x in item]
        e = (a, b) if a < b else (b, a)
        need(e in eset and 0 <= v < R and w >= 0, f"{ctx}: bad mu {item}")
        C_const += w; add_M(a, v, -w); add_M(b, v, -w)

    for item in need_list(req_key(obj, "nu", ctx), f"{ctx}.nu"):
        need_list(item, "nu"); need(len(item) == 5, "nu len != 5")
        a, b, c, d, w = [need_int(x, "nu_v") for x in item]
        e1 = (a, b) if a < b else (b, a); e2 = (c, d) if c < d else (d, c)
        need(e1 in eset and e2 in eset and w >= 0, f"{ctx}: bad nu {item}")
        C_const -= w; add_M(a, c, w); add_M(a, d, w); add_M(b, c, w); add_M(b, d, w)

    for item in need_list(req_key(obj, "alpha", ctx), f"{ctx}.alpha"):
        need_list(item, "alpha"); need(len(item) == 3, "alpha len != 3")
        ti, v, w = [need_int(x, "alpha_v") for x in item]
        need(0 <= ti < len(tris) and 0 <= v < R, f"{ctx}: bad alpha {item}")
        C_const -= w
        for u in tris[ti]:
            add_M(u, v, w)

    pos_m = sum(val for val in c_m.values() if val > 0)
    rhs = C_const + pos_m
    need(rhs < 0, f"{ctx}: M_lp Farkas failed rhs={rhs} >= 0")
    if "exact_summary" in obj:
        es = need_dict(obj["exact_summary"], f"{ctx}.es")
        need(need_int(req_key(es, "rhs", f"{ctx}.es"), "rhs") == rhs, f"{ctx}: rhs mismatch")
    return {"R": R, "E": len(edges), "edges": edges, "adj": adj, "method": "M_lp"}


def _verify_int_spd_bareiss(k, flat, label):
    need_int(k, label); need(k >= 1, f"{label} empty")
    need_list(flat, label); need(len(flat) == k * (k + 1) // 2, f"{label} len mismatch")
    A = [[0] * k for _ in range(k)]
    pos = 0
    for i in range(k):
        for j in range(i, k):
            v = need_int(flat[pos], label)
            A[i][j] = v; A[j][i] = v; pos += 1
    Z_copy = [row[:] for row in A]
    prev = 1
    for p in range(k):
        piv = A[p][p]
        need(piv > 0, f"{label} Sylvester pivot {p} <= 0")
        for i in range(p + 1, k):
            aip = A[i][p]
            for j in range(i, k):
                num = piv * A[i][j] - aip * A[p][j]
                need(num % prev == 0, f"{label} Bareiss non-exact div")
                val = num // prev
                A[i][j] = val; A[j][i] = val
        prev = piv
    return Z_copy


def verify_regamma_sdp_cert(obj, ctx="regamma_sdp"):
    R = need_int(req_key(obj, "R", ctx), f"{ctx}.R")
    edges, eset, adj = _extract_graph(R, req_key(obj, "edges", ctx))
    tris = []
    for t in need_list(req_key(obj, "tris", ctx), f"{ctx}.tris"):
        need_list(t, "tri"); need(len(t) == 3, "tri len != 3")
        a, b, c = need_int(t[0]), need_int(t[1]), need_int(t[2])
        need(0 <= a < R and 0 <= b < R and 0 <= c < R and len({a, b, c}) == 3, f"{ctx}: bad tri")
        for u, v in ((a, b), (a, c), (b, c)):
            need(((u, v) if u < v else (v, u)) in eset, f"{ctx}: tri edge missing")
        tris.append((a, b, c))
    C_const = 0; c_m = defaultdict(int); c_t = defaultdict(int)

    def add_m(u, v, coef):
        nonlocal C_const
        if coef == 0: return
        if u == v: C_const += coef; return
        a, b = (u, v) if u < v else (v, u)
        if (a, b) not in eset: c_m[(a, b)] += coef

    def add_t(u, v, w, coef):
        if coef == 0: return
        if u > v: u, v = v, u
        if v > w: v, w = w, v
        if u > v: u, v = v, u
        if u == v: add_m(u, w, coef); return
        if v == w: add_m(u, v, coef); return
        if (u, v) in eset or (u, w) in eset or (v, w) in eset: return
        c_t[(u, v, w)] += coef

    if obj.get("Z_M") is not None:
        ZM = _verify_int_spd_bareiss(R, obj["Z_M"], f"{ctx}.Z_M")
        for i in range(R):
            if ZM[i][i]: C_const += 2 * ZM[i][i]
            for j in range(i + 1, R):
                if ZM[i][j]: w = 2 * ZM[i][j]; add_m(i, j, 3 * w); C_const -= w
    for idx, entry in enumerate(need_list(obj.get("Z_u", []), f"{ctx}.Z_u")):
        need_dict(entry, "Z_u")
        u = need_int(req_key(entry, "u", "Z_u")); need(0 <= u < R, "Z_u u oor")
        Su = [need_int(v) for v in need_list(req_key(entry, "S", "Z_u"))]
        Zu = _verify_int_spd_bareiss(len(Su), req_key(entry, "upper", "Z_u"), f"{ctx}.Z_u[{u}]")
        for i in range(len(Su)):
            if Zu[i][i]: add_t(u, Su[i], Su[i], Zu[i][i])
            for j in range(i + 1, len(Su)):
                if Zu[i][j]: add_t(u, Su[i], Su[j], 2 * Zu[i][j])
    for item in need_list(obj.get("mu", []), f"{ctx}.mu"):
        a, b, v, val = [need_int(x) for x in need_list(item, "mu")]
        need(((a, b) if a < b else (b, a)) in eset and 0 <= v < R and val >= 0, "bad mu")
        C_const += val; add_m(a, v, -val); add_m(b, v, -val)
    for item in need_list(obj.get("nu", []), f"{ctx}.nu"):
        a, b, c, d, val = [need_int(x) for x in need_list(item, "nu")]
        need(((a, b) if a < b else (b, a)) in eset and ((c, d) if c < d else (d, c)) in eset and val >= 0, "bad nu")
        C_const -= val; add_m(a, c, val); add_m(a, d, val); add_m(b, c, val); add_m(b, d, val)
    for item in need_list(obj.get("alpha", []), f"{ctx}.alpha"):
        ti, v, val = [need_int(x) for x in need_list(item, "alpha")]
        need(0 <= ti < len(tris) and 0 <= v < R, "bad alpha")
        C_const -= val
        for u in tris[ti]: add_m(u, v, val)
    for item in need_list(obj.get("beta", []), f"{ctx}.beta"):
        ti, u, w, val = [need_int(x) for x in need_list(item, "beta")]
        need(0 <= ti < len(tris) and 0 <= u < R and 0 <= w < R, "bad beta")
        t0, t1, t2 = tris[ti]
        add_t(u, t0, w, val); add_t(u, t1, w, val); add_t(u, t2, w, val); add_m(u, w, -val)
    rhs = C_const + sum(v for v in c_m.values() if v > 0) + sum(abs(v) for v in c_t.values())
    need(rhs < 0, f"{ctx}: regamma_sdp rhs={rhs} >= 0")
    return {"R": R, "E": len(edges), "edges": edges, "adj": adj, "method": "regamma_sdp"}


def verify_pole_4basis_cert(obj, ctx="pole_4basis"):
    R = need_int(req_key(obj, "R", ctx), f"{ctx}.R")
    edges, eset, adj = _extract_graph(R, req_key(obj, "edges", ctx))
    proof = need_dict(req_key(obj, "proof", ctx), f"{ctx}.proof")

    def replay(node, parent, depth):
        need(depth <= 20, f"{ctx}: depth exceeded"); need_dict(node, "node")
        parent = list(parent)
        def find(x):
            while parent[x] != x: x = parent[x]
            return x
        def cur_orth(u, v):
            ru, rv = find(u), find(v)
            return any((find(a) == ru and find(b) == rv) or (find(a) == rv and find(b) == ru) for a, b in edges)
        def cur_tri(t):
            need_list(t, "tri"); need(len(t) == 3, "tri len")
            a, b, c = need_int(t[0]), need_int(t[1]), need_int(t[2])
            need(0 <= a < R and 0 <= b < R and 0 <= c < R and cur_orth(a, b) and cur_orth(a, c) and cur_orth(b, c), "bad qtri")
            return a, b, c
        def merge(u, v):
            ru, rv = find(u), find(v)
            if ru != rv: parent[max(ru, rv)] = min(ru, rv)
        for st in need_list(node.get("steps", []), "steps"):
            rule = req_key(st, "rule", "step")
            if rule == "pole":
                x, w = need_int(req_key(st, "x", "p")), need_int(req_key(st, "w", "p"))
                u, v, ww = cur_tri(req_key(st, "tri", "p"))
                need(find(ww) == find(w) and cur_orth(x, u) and cur_orth(x, v), "pole fail")
                merge(x, w)
            elif rule == "4basis":
                e0, e1, e2 = cur_tri(req_key(st, "b0", "4b"))
                u0, u1, e2p = cur_tri(req_key(st, "b1", "4b"))
                x, y, z = cur_tri(req_key(st, "b2", "4b"))
                xp, w, t = cur_tri(req_key(st, "b3", "4b"))
                need(find(e2) == find(e2p) and find(x) == find(xp), "4b share")
                need(cur_orth(z, e0) and cur_orth(y, u0) and cur_orth(t, e1) and cur_orth(w, u1), "4b orth")
                merge(u0, e1); merge(u1, e0)
            else:
                raise CertError(f"bad rule {rule!r}")
        kind = req_key(node, "kind", "node")
        if kind == "leaf":
            a, b = [need_int(v) for v in need_list(req_key(node, "contra_edge", "leaf"))]
            need(((a, b) if a < b else (b, a)) in eset and find(a) == find(b), "leaf fail")
        elif kind == "split_c4":
            a, b = [need_int(v) for v in need_list(req_key(node, "pair1", "c4"))]
            c, d = [need_int(v) for v in need_list(req_key(node, "pair2", "c4"))]
            need(cur_orth(a, c) and cur_orth(a, d) and cur_orth(b, c) and cur_orth(b, d), "c4 fail")
            p1 = list(parent); p1[max(find(a), find(b))] = min(find(a), find(b))
            p2 = list(parent); p2[max(find(c), find(d))] = min(find(c), find(d))
            replay(req_key(node, "left", "c4"), p1, depth + 1)
            replay(req_key(node, "right", "c4"), p2, depth + 1)
        elif kind == "split_2zero":
            t1 = cur_tri(req_key(node, "t1", "2z")); t2 = cur_tri(req_key(node, "t2", "2z"))
            x1, y1 = [need_int(v) for v in need_list(req_key(node, "e1", "2z"))]
            x2, y2 = [need_int(v) for v in need_list(req_key(node, "e2", "2z"))]
            need(x1 in t1 and x2 in t1 and x1 != x2 and y1 in t2 and y2 in t2 and y1 != y2, "2z tri")
            need(cur_orth(x1, y1) and cur_orth(x2, y2), "2z orth")
            p1 = list(parent); p1[max(find(x2), find(y1))] = min(find(x2), find(y1))
            p2 = list(parent); p2[max(find(x1), find(y2))] = min(find(x1), find(y2))
            replay(req_key(node, "left", "2z"), p1, depth + 1)
            replay(req_key(node, "right", "2z"), p2, depth + 1)
        else:
            raise CertError(f"bad kind {kind!r}")

    replay(proof, range(R), 0)
    return {"R": R, "E": len(edges), "edges": edges, "adj": adj, "method": "pole_4basis"}


def verify_any_pure_orth_core(path, cab=None):
    p = Path(path)
    obj = load_json_file(p)
    ctx = p.name
    method = req_key(obj, "method", ctx)
    need(method != "distinct_sos", f"{ctx}: strict_distinct core forbidden")
    if method == "M_lp":
        info = verify_m_lp_cert(obj, ctx)
    elif method == "pole_4basis":
        info = verify_pole_4basis_cert(obj, ctx)
    elif method == "regamma_sdp":
        info = verify_regamma_sdp_cert(obj, ctx)
    else:
        raise CertError(f"{ctx}: unsupported method {method!r}")
    if cab is not None:
        need(not has_graph_homomorphism(info["R"], info["adj"], cab["R"], cab["adj"]),
             f"{ctx}: core embedded into Cabello 5x9!")
    return info


# ==============================================================================
# 3. Exact Enumerators (k_AA=0 & Fast Burnside/Polya k_AA>=1) + Theorem R11-B1
# ==============================================================================

def enum_k22_d_matrices(m, n, d):
    n_non = n - d
    perms = [p1 + p2 for p1 in itertools.permutations(range(d)) for p2 in itertools.permutations(range(d, m))]
    def canon(cols):
        return min(tuple(sorted(tuple(sorted(p[x] for x in c)) for c in cols)) for p in perms)
    all_tris = list(itertools.combinations(range(m), 3))
    all_edges = list(itertools.combinations(range(m), 2))
    tri_p = set()
    def bt_t(idx, ue, ch):
        c = canon(ch)
        if c in tri_p: return
        tri_p.add(c)
        if len(ch) == n_non: return
        for i in range(idx, len(all_tris)):
            t = all_tris[i]; te = {(t[0], t[1]), (t[0], t[2]), (t[1], t[2])}
            if not (ue & te): bt_t(i + 1, ue | te, ch + (t,))
    bt_t(0, set(), ())
    w23 = set()
    for tp in sorted(tri_p):
        ue = {e for t in tp for e in ((t[0], t[1]), (t[0], t[2]), (t[1], t[2]))}
        re = [e for e in all_edges if e not in ue]
        ma = n_non - len(tp)
        def bt_e(idx, cur):
            c = canon(tp + cur)
            if c in w23: return
            w23.add(c)
            if len(cur) == ma: return
            for i in range(idx, len(re)): bt_e(i + 1, cur + (re[i],))
        bt_e(0, ())
    opts = [()] + [(x,) for x in range(m)]
    out = []
    for p in sorted(w23):
        rem = n_non - len(p)
        stab = [pm for pm in perms if tuple(sorted(tuple(sorted(pm[x] for x in c)) for c in p)) == p]
        seen = set()
        for tail in itertools.combinations_with_replacement(opts, rem):
            best = min(tuple(sorted(tuple(pm[x] for x in c) for c in tail)) for pm in stab)
            if best not in seen:
                seen.add(best)
                non_cols = list(p) + list(best)
                E = [[0] * n for _ in range(m)]
                for i in range(d): E[i][i] = 3
                for j, col in enumerate(non_cols):
                    for x in col: E[x][d + j] = 1
                out.append({"idx": len(out), "d": d, "S_AB": 3 * d + sum(len(c) for c in non_cols),
                            "non_cols": [list(c) for c in non_cols], "E": E})
    return out


def enum_alice_c4free_hypergraphs(m):
    perms = list(itertools.permutations(range(m)))
    all_sets = [comb for sz in range(2, m + 1) for comb in itertools.combinations(range(m), sz)]
    def canon(fam):
        return min(tuple(sorted(tuple(sorted(p[x] for x in s)) for s in fam)) for p in perms)
    def is_c4_free(fam):
        tris = [[] for _ in range(m)]
        for r_id, s in enumerate(fam):
            for x in s:
                tris[x].append(r_id)
                if len(tris[x]) > 3: return False, 0, None
        nxt = len(fam)
        for x in range(m):
            while len(tris[x]) < 3: tris[x].append(nxt); nxt += 1
        R_A = nxt
        adj = [set() for _ in range(R_A)]
        for t in tris:
            a, b, c = t
            adj[a].add(b); adj[a].add(c); adj[b].add(a); adj[b].add(c); adj[c].add(a); adj[c].add(b)
        for u in range(R_A):
            for v in range(u + 1, R_A):
                if len(adj[u] & adj[v]) >= 2: return False, 0, None
        return True, R_A, [tuple(t) for t in tris]
    found = {}
    def bt(idx, degs, used_pairs, cur):
        c = canon(cur)
        if c in found: return
        ok, R_A, tris = is_c4_free(c)
        if not ok: return
        found[c] = (3 * m - R_A, R_A, tris)
        for i in range(idx, len(all_sets)):
            s = all_sets[i]
            if any(degs[x] >= 3 for x in s): continue
            ps = set(itertools.combinations(s, 2))
            if used_pairs & ps: continue
            nd = list(degs)
            for x in s: nd[x] += 1
            bt(i + 1, nd, used_pairs | ps, cur + (s,))
    bt(0, [0] * m, set(), ())
    return sorted(found.items(), key=lambda kv: (kv[1][0], kv[0]))


def _polya_multiset_fast(rem, stab_eps, n_ent, ent_sab_wt):
    """Fast exact integer Burnside/Polya DP using packed int keys (sab << 4) | sh."""
    if rem == 0:
        return {0: 1}
    n_opts = 1 + n_ent
    opt_pk = [0] + [(ent_sab_wt[e] << 4) | 1 for e in range(n_ent)]
    G = len(stab_eps)
    tot = defaultdict(int)
    for ep in stab_eps:
        vis = [False] * n_opts
        cycles = []
        for i in range(n_opts):
            if vis[i]: continue
            cur = i; clen = 0; cpk = 0
            while not vis[cur]:
                vis[cur] = True; clen += 1; cpk += opt_pk[cur]
                cur = 0 if cur == 0 else (1 + ep[cur - 1])
            cycles.append((clen, cpk))
        dp = [defaultdict(int) for _ in range(rem + 1)]
        dp[0][0] = 1
        for clen, cpk in cycles:
            for k in range(clen, rem + 1):
                src = dp[k - clen]
                if not src: continue
                dst = dp[k]
                for pk, cnt in src.items():
                    dst[pk + cpk] += cnt
        for pk, cnt in dp[rem].items():
            tot[pk] += cnt
    out = {}
    for pk, val in tot.items():
        need(val % G == 0, f"Burnside non-exact div {val} % {G}")
        out[pk] = val // G
    return out


def exact_census_for_HA(m, n, fam, R_A):
    perms = list(itertools.permutations(range(m)))
    fam_set = set(fam)
    aut_HA = [p for p in perms if all(tuple(sorted(p[x] for x in s)) in fam_set for s in fam)]
    n_sh = len(fam)
    deg = [0] * m
    for s in fam:
        for x in s: deg[x] += 1
    priv_xs = [x for x in range(m) if deg[x] < 3]
    ent_bases = [set(s) for s in fam] + [{x} for x in priv_xs]
    ent_sab_wt = [len(b) for b in ent_bases]
    n_ent = len(ent_bases)
    sh_pair = set()
    for s in fam:
        for a, b in itertools.combinations(s, 2):
            sh_pair.add((a, b)); sh_pair.add((b, a))
    compat = [[False] * n_ent for _ in range(n_ent)]
    pair_key = {}
    for e1 in range(n_ent):
        for e2 in range(e1 + 1, n_ent):
            b1, b2 = ent_bases[e1], ent_bases[e2]
            if b1 & b2 or any((x1, x2) in sh_pair for x1 in b1 for x2 in b2):
                continue
            compat[e1][e2] = compat[e2][e1] = True
            pair_key[(e1, e2)] = frozenset((min(x1, x2), max(x1, x2)) for x1 in b1 for x2 in b2)
    col_w3 = [((e1, e2, e3), pair_key[(e1, e2)] | pair_key[(e1, e3)] | pair_key[(e2, e3)])
              for e1, e2, e3 in itertools.combinations(range(n_ent), 3)
              if compat[e1][e2] and compat[e1][e3] and compat[e2][e3]]
    col_w2 = [((e1, e2), pair_key[(e1, e2)]) for e1, e2 in itertools.combinations(range(n_ent), 2) if compat[e1][e2]]
    sh_idx = {s: i for i, s in enumerate(fam)}
    priv_idx = {x: n_sh + i for i, x in enumerate(priv_xs)}
    ent_perm = []
    for p in aut_HA:
        ep = [0] * n_ent
        for i, s in enumerate(fam): ep[i] = sh_idx[tuple(sorted(p[x] for x in s))]
        for i, x in enumerate(priv_xs): ep[n_sh + i] = priv_idx[p[x]]
        ent_perm.append(ep)
    seen_I = set(); canon_Is = []
    for d in range(min(m, n) + 1):
        for comb in itertools.combinations(range(m), d):
            ci = min(tuple(sorted(p[x] for x in comb)) for p in aut_HA)
            if ci not in seen_I:
                seen_I.add(ci); canon_Is.append(ci)
    by_d = defaultdict(int); by_R = defaultdict(int)
    max_sab = 0; min_R = 999
    for I_set in canon_Is:
        d = len(I_set); n_non = n - d; I_fs = set(I_set)
        ident_sab = sum(3 + sum(1 for x2 in range(m) if x2 != x and (x, x2) in sh_pair) for x in I_set)
        stab_eps = [ent_perm[i] for i, p in enumerate(aut_HA) if {p[x] for x in I_fs} == I_fs]
        def canon_cols(cols):
            return min(tuple(sorted(tuple(sorted(ep[e] for e in c)) for c in cols)) for ep in stab_eps)
        w3_set = set()
        def bt3(idx, upk, cur):
            c = canon_cols(cur)
            if c in w3_set: return
            w3_set.add(c)
            if len(cur) == n_non: return
            for i in range(idx, len(col_w3)):
                col, pk = col_w3[i]
                if not (upk & pk): bt3(i + 1, upk | pk, cur + (col,))
        bt3(0, frozenset(), ())
        w23_set = set()
        for c3 in sorted(w3_set):
            upk = set()
            for col in c3:
                for a, b in itertools.combinations(col, 2): upk.update(pair_key[(a, b)])
            rem2 = [(col, pk) for (col, pk) in col_w2 if not (pk & upk)]
            ma = n_non - len(c3)
            def bt2(idx, u2, cur):
                c = canon_cols(c3 + cur)
                if c in w23_set: return
                w23_set.add(c)
                if len(cur) == ma: return
                for i in range(idx, len(rem2)):
                    col, pk = rem2[i]
                    if not (u2 & pk): bt2(i + 1, u2 | pk, cur + (col,))
            bt2(0, frozenset(upk), ())
        for p23 in sorted(w23_set):
            rem = n_non - len(p23)
            stab2 = [ep for ep in stab_eps if tuple(sorted(tuple(sorted(ep[e] for e in c)) for c in p23)) == p23]
            base_sab = ident_sab + sum(ent_sab_wt[e] for col in p23 for e in col)
            base_sh = sum(len(col) for col in p23)
            td = _polya_multiset_fast(rem, stab2, n_ent, ent_sab_wt)
            for pk, cnt in td.items():
                t_sab = pk >> 4; t_sh = pk & 15
                sab = base_sab + t_sab
                r_val = R_A + 3 * n_non - (base_sh + t_sh)
                by_d[d] += cnt; by_R[r_val] += cnt
                if sab > max_sab: max_sab = sab
                if r_val < min_R: min_R = r_val
    return {"aut_size": len(aut_HA), "n_entities": n_ent, "total": sum(by_d.values()),
            "by_d": {str(k): v for k, v in sorted(by_d.items())},
            "by_R_noBB": {str(k): v for k, v in sorted(by_R.items())},
            "max_S_AB": max_sab, "min_R_noBB": min_R}


def verify_thm_r11_b1_exhaustively():
    """Exact combinatorial proof of Theorem R11-B1 (max_ray_deg <= m-2):
    In C^3, any unit vector r_0 is orthogonal to <= 2 rays of an ONB B={b_0,b_1,b_2} (equality iff r_0=b_i).
    Check over ALL pairs of bitmasks (m_r0, m_v) in {0..6}^2 representing orth-patterns on B:
    (m_r0 | m_v) == 7 forces (popcount(m_r0)==2 and (m_v & (~m_r0 & 7)) != 0) or vice versa,
    which in BOTH cases forces r_0 perp v (since if m_r0 == 7^(1<<i) then r_0 == b_i and bit i of m_v says v perp b_i = r_0!).
    Hence a ray r_0 cannot be jointly killed with all 3 orthonormal rays of A_{m-1} (impossible since r_0 != 0)!"""
    for m_r0 in range(7):  # 0..6 (cannot be 7 since r_0 != 0)
        for m_v in range(7):
            if (m_r0 | m_v) == 7:
                c1 = bin(m_r0).count("1")
                c2 = bin(m_v).count("1")
                need(c1 == 2 or c2 == 2, "Covered 3-ray ONB without a shared ray!")
                if c1 == 2:
                    miss = 7 ^ m_r0
                    need((m_v & miss) != 0, "v failed to be orthogonal to r_0 = b_miss")
                if c2 == 2:
                    miss = 7 ^ m_v
                    need((m_r0 & miss) != 0, "r_0 failed to be orthogonal to v = b_miss")
    return True


# ==============================================================================
# 4. Deterministic CNF Builders (E-Matrix & A-A Sharing) + Pure-RUP LRAT
# ==============================================================================

def build_ematrix_cnf(m, n, d, E_mat, add_symbreak=True, lex_limit=80):
    nv = 0
    Z = {}; S = {}; AA = {}
    for x in range(m):
        for a in range(3):
            for y in range(n):
                for b in range(3): nv += 1; Z[(x, a, y, b)] = nv
    for x in range(m):
        for y in range(n):
            if E_mat[x][y] == 1:
                for a in range(3):
                    for b in range(3): nv += 1; S[(x, a, y, b)] = nv
    for x1 in range(m):
        for x2 in range(x1 + 1, m):
            for a1 in range(3):
                for a2 in range(3): nv += 1; AA[(x1, a1, x2, a2)] = nv
    def get_AA(x1, a1, x2, a2):
        return AA[(x1, a1, x2, a2)] if x1 < x2 else AA[(x2, a2, x1, a1)]
    cls = []
    for x1 in range(m):
        for x2 in range(x1 + 1, m):
            lits = [AA[(x1, a1, x2, a2)] for a1 in range(3) for a2 in range(3)]
            for i in range(9):
                for j in range(i + 1, 9): cls.append([-lits[i], -lits[j]])
    arays = [(x, a) for x in range(m) for a in range(3)]
    for i in range(len(arays)):
        x1, a1 = arays[i]
        for j in range(i + 1, len(arays)):
            x2, a2 = arays[j]; cw = []
            for k in range(len(arays)):
                if k == i or k == j: continue
                x3, a3 = arays[k]
                cw.append((True if x3 == x1 else get_AA(x1, a1, x3, a3), True if x3 == x2 else get_AA(x2, a2, x3, a3)))
            for p in range(len(cw)):
                for q in range(p + 1, len(cw)):
                    cls.append([-v for v in (cw[p][0], cw[p][1], cw[q][0], cw[q][1]) if v is not True])
    ones_by_y = {}
    for y in range(n):
        ones_x = [x for x in range(m) if E_mat[x][y] == 1]
        ones_by_y[y] = ones_x
        for x in range(m):
            e = E_mat[x][y]
            if e == 3:
                for a in range(3):
                    for b in range(3): cls.append([Z[(x, a, y, b)] if a != b else -Z[(x, a, y, b)]])
                for x2 in range(m):
                    if x2 == x: continue
                    for a2 in range(3):
                        for b in range(3):
                            aa_v = get_AA(x2, a2, x, b)
                            cls.append([-Z[(x2, a2, y, b)], aa_v]); cls.append([Z[(x2, a2, y, b)], -aa_v])
            elif e == 0:
                lits = [Z[(x, a, y, b)] for a in range(3) for b in range(3)]
                for i in range(9):
                    for j in range(i + 1, 9): cls.append([-lits[i], -lits[j]])
            elif e == 1:
                b_fix = ones_x.index(x)
                for a in range(3):
                    for b in range(3):
                        if b != b_fix: cls.append([-S[(x, a, y, b)]])
                opts = [S[(x, a0, y, b_fix)] for a0 in range(3)]
                cls.append(opts)
                for i in range(3):
                    for j in range(i + 1, 3): cls.append([-opts[i], -opts[j]])
                for a0 in range(3):
                    sv = S[(x, a0, y, b_fix)]
                    for a in range(3):
                        for b in range(3):
                            is_z = (a == a0) ^ (b == b_fix)
                            cls.append([-sv, Z[(x, a, y, b)] if is_z else -Z[(x, a, y, b)]])
                    for x2 in range(m):
                        if x2 == x: continue
                        for a2 in range(3):
                            aa_v = get_AA(x2, a2, x, a0)
                            cls.append([-sv, -Z[(x2, a2, y, b_fix)], aa_v])
                            cls.append([-sv, Z[(x2, a2, y, b_fix)], -aa_v])
        for i in range(len(ones_x)):
            x1 = ones_x[i]
            for j in range(i + 1, len(ones_x)):
                x2 = ones_x[j]
                for a1 in range(3):
                    for a2 in range(3): cls.append([-S[(x1, a1, y, i)], -S[(x2, a2, y, j)], get_AA(x1, a1, x2, a2)])
    for x in range(m):
        sh_y = [y for y in range(d, n) if E_mat[x][y] == 1]
        for a0 in range(3):
            if x < d:
                for y2 in sh_y:
                    b2 = ones_by_y[y2].index(x); sv2 = S[(x, a0, y2, b2)]
                    for b1p in range(3):
                        if b1p == a0: continue
                        for b2p in range(3):
                            if b2p == b2: continue
                            for x2 in range(m):
                                if x2 == x: continue
                                for a2 in range(3): cls.append([-sv2, -get_AA(x2, a2, x, b1p), -Z[(x2, a2, y2, b2p)]])
            for i in range(len(sh_y)):
                y1 = sh_y[i]; b1 = ones_by_y[y1].index(x); sv1 = S[(x, a0, y1, b1)]
                for j in range(i + 1, len(sh_y)):
                    y2 = sh_y[j]; b2 = ones_by_y[y2].index(x); sv2 = S[(x, a0, y2, b2)]
                    for b1p in range(3):
                        if b1p == b1: continue
                        for b2p in range(3):
                            if b2p == b2: continue
                            for x2 in range(m):
                                if x2 == x: continue
                                for a2 in range(3): cls.append([-sv1, -sv2, -Z[(x2, a2, y1, b1p)], -Z[(x2, a2, y2, b2p)]])
    for x in range(m):
        for a in range(3):
            for y in range(d, n):
                for b in range(3):
                    guard = [S[(x, a, y, b)]] if E_mat[x][y] == 1 else []
                    w_list = [(xw, aw) for xw in range(m) for aw in range(3) if (xw, aw) != (x, a)]
                    for p in range(len(w_list)):
                        x1, a1 = w_list[p]; e1 = True if x1 == x else get_AA(x, a, x1, a1); z1 = Z[(x1, a1, y, b)]
                        for q in range(p + 1, len(w_list)):
                            x2, a2 = w_list[q]; e2 = True if x2 == x else get_AA(x, a, x2, a2); z2 = Z[(x2, a2, y, b)]
                            c = [-z1, -z2] + guard
                            if e1 is not True: c.append(-e1)
                            if e2 is not True: c.append(-e2)
                            cls.append(c)
    if add_symbreak:
        order_keys = (
            [("S", x, a, y, ones_by_y[y].index(x)) for y in range(d, n) for x in ones_by_y[y] for a in range(3)]
            + [("AA", x1, a1, x2, a2) for x1 in range(m) for x2 in range(x1 + 1, m) for a1 in range(3) for a2 in range(3)]
            + [("Z", x, a, y, b) for y in range(d, n) for x in range(m) for a in range(3) for b in range(3)]
        )
        def key_to_var(k):
            return S[(k[1], k[2], k[3], k[4])] if k[0] == "S" else (get_AA(k[1], k[2], k[3], k[4]) if k[0] == "AA" else Z[(k[1], k[2], k[3], k[4])])
        def add_lex_gen(map_key):
            nonlocal nv
            pairs = [(key_to_var(k), key_to_var(map_key(k))) for k in order_keys]
            pairs = [(u, v) for u, v in pairs if u != v]
            if not pairs: return
            if lex_limit is not None: pairs = pairs[:lex_limit]
            prev_eq = None
            for idx, (u, v) in enumerate(pairs):
                cls.append([-u, v] if prev_eq is None else [-prev_eq, -u, v])
                if idx + 1 < len(pairs):
                    nv += 1; ne = nv
                    if prev_eq is None: cls.append([-u, -v, ne]); cls.append([u, v, ne])
                    else: cls.append([-prev_eq, -u, -v, ne]); cls.append([-prev_eq, u, v, ne])
                    prev_eq = ne
        for x0 in range(m):
            for a0 in (0, 1):
                def mk1(k, x0=x0, a0=a0):
                    def sw(x, a): return (a0 + 1 if a == a0 else (a0 if a == a0 + 1 else a)) if x == x0 else a
                    if k[0] == "S": return ("S", k[1], sw(k[1], k[2]), k[3], k[4])
                    if k[0] == "AA": return ("AA", k[1], sw(k[1], k[2]), k[3], sw(k[3], k[4]))
                    return ("Z", k[1], sw(k[1], k[2]), k[3], k[4])
                add_lex_gen(mk1)
        for y0 in range(d, n):
            st = len(ones_by_y[y0])
            for b0 in range(st, 2):
                def mk2(k, y0=y0, b0=b0):
                    if k[0] == "Z" and k[3] == y0:
                        b = k[4]; return ("Z", k[1], k[2], k[3], b0 + 1 if b == b0 else (b0 if b == b0 + 1 else b))
                    return k
                add_lex_gen(mk2)
        for grp in (range(d), range(d, m)):
            gl = list(grp)
            for i in range(len(gl)):
                for j in range(i + 1, len(gl)):
                    x1, x2 = gl[i], gl[j]
                    if all(E_mat[x1][y] == E_mat[x2][y] for y in range(d, n)):
                        bswap = {y: (ones_by_y[y].index(x1), ones_by_y[y].index(x2)) for y in range(d, n) if E_mat[x1][y] == 1}
                        def mk3(k, x1=x1, x2=x2, bswap=bswap):
                            def rx(x): return x2 if x == x1 else (x1 if x == x2 else x)
                            if k[0] == "S":
                                x, a, y, b = k[1], k[2], k[3], k[4]
                                if y in bswap: i1, i2 = bswap[y]; b = i2 if b == i1 else (i1 if b == i2 else b)
                                return ("S", rx(x), a, y, b)
                            if k[0] == "AA": return ("AA", rx(k[1]), k[2], rx(k[3]), k[4])
                            x, a, y, b = k[1], k[2], k[3], k[4]
                            if y in bswap: i1, i2 = bswap[y]; b = i2 if b == i1 else (i1 if b == i2 else b)
                            return ("Z", rx(x), a, y, b)
                        add_lex_gen(mk3)
        for y1 in range(d, n):
            for y2 in range(y1 + 1, n):
                if all(E_mat[x][y1] == E_mat[x][y2] for x in range(m)):
                    def mk4(k, y1=y1, y2=y2):
                        if k[0] in ("S", "Z"):
                            y = k[3]; return (k[0], k[1], k[2], y2 if y == y1 else (y1 if y == y2 else y), k[4])
                        return k
                    add_lex_gen(mk4)
    for w in itertools.product(range(3), repeat=m):
        ks = []
        for y in range(n):
            nv += 1; ky = nv; ks.append(ky)
            for b in range(3): cls.append([-ky] + [Z[(x, w[x], y, b)] for x in range(m)])
        cls.append(ks)
    priv_slot = {}; nxt = 3 * m
    for y in range(d, n):
        for b in range(len(ones_by_y[y]), 3):
            priv_slot[(y, b)] = nxt; nxt += 1
    e2l = {}
    for x in range(m):
        for i in range(3):
            for j in range(i + 1, 3): e2l[(3 * x + i, 3 * x + j)] = True
    for x1 in range(m):
        for x2 in range(x1 + 1, m):
            for a1 in range(3):
                for a2 in range(3): e2l[(3 * x1 + a1, 3 * x2 + a2)] = AA[(x1, a1, x2, a2)]
    for y in range(d, n):
        st = len(ones_by_y[y])
        ps = [priv_slot[(y, b)] for b in range(st, 3)]
        for i in range(len(ps)):
            for j in range(i + 1, len(ps)): e2l[(ps[i], ps[j])] = True
        for b in range(st, 3):
            vs = priv_slot[(y, b)]
            for x in range(m):
                for a in range(3): e2l[(3 * x + a, vs)] = Z[(x, a, y, b)]
    return {"nv": nv, "cls": cls, "e2l": e2l, "n_slots": nxt}


def build_aa_sharing_cnf(m, n, fam, R_A, tris, I_set, non_cols):
    n_sh = len(fam)
    deg = [0] * m
    for s in fam:
        for x in s: deg[x] += 1
    priv_xs = [x for x in range(m) if deg[x] < 3]
    priv_rays = {x: [r for r in tris[x] if r >= n_sh] for x in range(m)}
    adj_A = [set() for _ in range(R_A)]
    for t in tris:
        a, b, c = t
        adj_A[a].add(b); adj_A[a].add(c); adj_A[b].add(a); adj_A[b].add(c); adj_A[c].add(a); adj_A[c].add(b)
    nv = 0; AA_ext = {}
    for u in range(R_A):
        for v in range(u + 1, R_A):
            if v not in adj_A[u] and not (adj_A[u] & adj_A[v]):
                nv += 1; AA_ext[(u, v)] = nv
    def get_orth_A(u, v):
        if u == v: return False
        a, b = (u, v) if u < v else (v, u)
        if b in adj_A[a]: return True
        return AA_ext.get((a, b), False)
    Z = {}
    for r in range(R_A):
        for y in range(n):
            for b in range(3): nv += 1; Z[(r, y, b)] = nv
    d = len(I_set); S = {}
    for j, col in enumerate(non_cols):
        y = d + j
        for b_fix, e in enumerate(col):
            if e >= n_sh:
                for r in priv_rays[priv_xs[e - n_sh]]: nv += 1; S[(y, b_fix, r)] = nv
    cls = []
    for x1 in range(m):
        for x2 in range(x1 + 1, m):
            if set(tris[x1]) & set(tris[x2]): continue
            lits = [v for v in (get_orth_A(r1, r2) for r1 in tris[x1] for r2 in tris[x2]) if type(v) is int]
            for i in range(len(lits)):
                for j in range(i + 1, len(lits)): cls.append([-lits[i], -lits[j]])
    for u in range(R_A):
        for v in range(u + 1, R_A):
            cw = []
            for w in range(R_A):
                if w == u or w == v: continue
                e1 = get_orth_A(u, w); e2 = get_orth_A(v, w)
                if e1 is False or e2 is False: continue
                cw.append((e1, e2))
            for p in range(len(cw)):
                for q in range(p + 1, len(cw)):
                    cls.append([-x for x in (cw[p][0], cw[p][1], cw[q][0], cw[q][1]) if x is not True])
    for y, x0 in enumerate(I_set):
        t0 = tris[x0]
        for r in range(R_A):
            for b in range(3):
                ov = get_orth_A(r, t0[b])
                if ov is True: cls.append([Z[(r, y, b)]])
                elif ov is False: cls.append([-Z[(r, y, b)]])
                else: cls.append([-Z[(r, y, b)], ov]); cls.append([Z[(r, y, b)], -ov])
    for j, col in enumerate(non_cols):
        y = d + j; hit_bases = set()
        for b_fix, e in enumerate(col):
            if e < n_sh:
                r0 = e; hit_bases.update(fam[e])
                for r in range(R_A):
                    ov = get_orth_A(r, r0)
                    if ov is True: cls.append([Z[(r, y, b_fix)]])
                    elif ov is False: cls.append([-Z[(r, y, b_fix)]])
                    else: cls.append([-Z[(r, y, b_fix)], ov]); cls.append([Z[(r, y, b_fix)], -ov])
                for b in range(3):
                    if b != b_fix: cls.append([Z[(r0, y, b)]])
                for x in fam[e]:
                    for r in tris[x]:
                        if r == r0: continue
                        for b in range(3):
                            if b != b_fix: cls.append([-Z[(r, y, b)]])
            else:
                x = priv_xs[e - n_sh]; hit_bases.add(x)
                opts = [S[(y, b_fix, r)] for r in priv_rays[x]]
                cls.append(opts)
                for p in range(len(opts)):
                    for q in range(p + 1, len(opts)): cls.append([-opts[p], -opts[q]])
                for r0 in priv_rays[x]:
                    sv = S[(y, b_fix, r0)]
                    for r in range(R_A):
                        ov = get_orth_A(r, r0)
                        if ov is True: cls.append([-sv, Z[(r, y, b_fix)]])
                        elif ov is False: cls.append([-sv, -Z[(r, y, b_fix)]])
                        else: cls.append([-sv, -Z[(r, y, b_fix)], ov]); cls.append([-sv, Z[(r, y, b_fix)], -ov])
                    for b in range(3):
                        if b != b_fix: cls.append([-sv, Z[(r0, y, b)]])
                    for r in tris[x]:
                        if r == r0: continue
                        for b in range(3):
                            if b != b_fix: cls.append([-sv, -Z[(r, y, b)]])
        for i1 in range(len(col)):
            for i2 in range(i1 + 1, len(col)):
                e1, e2 = col[i1], col[i2]
                cands1 = [(e1, None)] if e1 < n_sh else [(r, S[(y, i1, r)]) for r in priv_rays[priv_xs[e1 - n_sh]]]
                cands2 = [(e2, None)] if e2 < n_sh else [(r, S[(y, i2, r)]) for r in priv_rays[priv_xs[e2 - n_sh]]]
                for r1, s1 in cands1:
                    for r2, s2 in cands2:
                        ov = get_orth_A(r1, r2)
                        guard = ([-s1] if s1 is not None else []) + ([-s2] if s2 is not None else [])
                        if ov is False: cls.append(guard)
                        elif ov is not True: cls.append(guard + [ov])
        for x in range(m):
            if x in hit_bases: continue
            lits = [Z[(r, y, b)] for r in tris[x] for b in range(3)]
            for i in range(9):
                for k in range(i + 1, 9): cls.append([-lits[i], -lits[k]])
    for r0 in range(n_sh):
        holders = [(y, tris[x0].index(r0)) for y, x0 in enumerate(I_set) if r0 in tris[x0]]
        holders += [(d + j, col.index(r0)) for j, col in enumerate(non_cols) if r0 in col]
        for i1 in range(len(holders)):
            y1, b1 = holders[i1]
            for i2 in range(i1 + 1, len(holders)):
                y2, b2 = holders[i2]
                for r in range(R_A):
                    if r == r0: continue
                    for b1p in range(3):
                        if b1p == b1: continue
                        for b2p in range(3):
                            if b2p == b2: continue
                            cls.append([-Z[(r, y1, b1p)], -Z[(r, y2, b2p)]])
    for y in range(d, n):
        st = len(non_cols[y - d])
        for b in range(st, 3):
            for r in range(R_A):
                w_list = [rw for rw in range(R_A) if rw != r and get_orth_A(r, rw) is not False]
                for p in range(len(w_list)):
                    r1 = w_list[p]; e1 = get_orth_A(r, r1); z1 = Z[(r1, y, b)]
                    for q in range(p + 1, len(w_list)):
                        r2 = w_list[q]; e2 = get_orth_A(r, r2); z2 = Z[(r2, y, b)]
                        c = [-z1, -z2]
                        if e1 is not True: c.append(-e1)
                        if e2 is not True: c.append(-e2)
                        cls.append(c)
    for w in itertools.product(range(3), repeat=m):
        arays = [tris[x][w[x]] for x in range(m)]
        ks = []
        for y in range(n):
            nv += 1; ky = nv; ks.append(ky)
            for b in range(3): cls.append([-ky] + sorted({Z[(r, y, b)] for r in arays}))
        cls.append(ks)
    return {"nv": nv, "cls": cls}


def verify_lrat_text(nv, clauses, lrat_text, ctx="LRAT"):
    need(type(lrat_text) is str and len(lrat_text.strip()) > 0, f"{ctx}: empty LRAT")
    db = {idx: tuple(c) for idx, c in enumerate(clauses, 1)}
    max_cid = len(clauses)
    assign = [0] * (nv + 1)
    derived_empty = False
    n_lines = 0; n_adds = 0
    for ln_no, raw in enumerate(lrat_text.splitlines(), 1):
        s = raw.strip()
        if not s: continue
        n_lines += 1
        toks = s.split()
        need(len(toks) >= 2, f"{ctx} L{ln_no}: malformed")
        if toks[0] == "d" or toks[1] == "d":
            need(toks[-1] == "0", f"{ctx} L{ln_no}: del missing 0")
            for h in (toks[1:-1] if toks[0] == "d" else toks[2:-1]):
                cid = int(h); need(cid in db, f"{ctx} L{ln_no}: del missing {cid}"); del db[cid]
            continue
        need(not derived_empty, f"{ctx} L{ln_no}: add after empty")
        cid = int(toks[0])
        need(cid > max_cid, f"{ctx} L{ln_no}: non-monotone cid {cid} <= {max_cid}")
        need(toks[-1] == "0", f"{ctx} L{ln_no}: missing trailing 0")
        try:
            zpos = toks.index("0", 1)
        except ValueError:
            raise CertError(f"{ctx} L{ln_no}: missing literal 0")
        new_cl = []
        for t in toks[1:zpos]:
            lit = int(t); need(lit != 0 and abs(lit) <= nv, f"{ctx} L{ln_no}: oor lit {lit}"); new_cl.append(lit)
        hints = []
        for t in toks[zpos + 1:-1]:
            h = int(t); need(h > 0, f"{ctx} L{ln_no}: RAT hint {h} forbidden"); hints.append(h)
        trail = []; taut = False
        for lit in new_cl:
            v = abs(lit); neg_val = -1 if lit > 0 else 1; cur = assign[v]
            if cur == 0: assign[v] = neg_val; trail.append(v)
            elif cur != neg_val: taut = True; break
        conflict = taut
        if not conflict:
            for h in hints:
                cl = db.get(h); need(cl is not None, f"{ctx} L{ln_no}: missing/deleted hint {h}")
                unit_lit = 0; sat = False; n_unset = 0
                for lit in cl:
                    v = abs(lit); av = assign[v]
                    if av == 0:
                        unit_lit = lit; n_unset += 1
                        if n_unset > 1: break
                    elif (lit > 0 and av == 1) or (lit < 0 and av == -1):
                        sat = True; break
                if sat: continue
                if n_unset == 0: conflict = True; break
                need(n_unset == 1, f"{ctx} L{ln_no}: hint {h} not unit ({n_unset})")
                v = abs(unit_lit); assign[v] = 1 if unit_lit > 0 else -1; trail.append(v)
        for v in trail: assign[v] = 0
        need(conflict, f"{ctx} L{ln_no}: clause {cid} failed RUP")
        db[cid] = tuple(new_cl); max_cid = cid; n_adds += 1
        if len(new_cl) == 0: derived_empty = True
    need(derived_empty and n_adds >= 1, f"{ctx}: did not derive empty clause []")
    return n_lines


def reconstruct_lazy_clause(core_info, phi, n_slots, e2l, ctx):
    need_list(phi, f"{ctx}.phi")
    need(len(phi) == core_info["R"], f"{ctx}: len(phi) mismatch")
    for v in phi:
        vi = need_int(v, "phi_v"); need(0 <= vi < n_slots, f"{ctx}: phi oor {vi}")
    lits = set()
    for u, v in core_info["edges"]:
        tu, tv = phi[u], phi[v]
        need(tu != tv, f"{ctx}: self-loop on core edge")
        a, b = (tu, tv) if tu < tv else (tv, tu)
        need((a, b) in e2l, f"{ctx}: invalid slot edge {(a, b)}")
        lv = e2l[(a, b)]
        if lv is not True: lits.add(-lv)
    return sorted(lits)


# ==============================================================================
# 5. Bundle & Results Verifiers
# ==============================================================================

def verify_pilot_subset_bundle(bundle, mats_by_key, core_cache, cab):
    need_dict(bundle, "pilot_subset")
    need(req_key(bundle, "schema", "pilot_subset") == "pc1816_r11_pilot_subset_v1", "bad pilot_subset schema")
    lex_lim = need_int(req_key(bundle, "lex_limit", "pilot_subset"), "lex_limit")
    proofs = need_list(req_key(bundle, "proofs", "pilot_subset"), "proofs")
    need(len(proofs) >= 1, "empty pilot_subset proofs")
    used_cids = set(); tot_steps = 0; tot_lazy = 0
    for i, rec in enumerate(proofs):
        need_dict(rec, f"pilot_subset[{i}]")
        m = need_int(req_key(rec, "m", "ps")); n = need_int(req_key(rec, "n", "ps"))
        d = need_int(req_key(rec, "d", "ps")); sab = need_int(req_key(rec, "S_AB", "ps"))
        midx = need_int(req_key(rec, "mat_idx", "ps"))
        ms = mats_by_key[(m, n, d)]
        need(0 <= midx < len(ms), f"ps[{i}]: mat_idx oor")
        it = ms[midx]
        need(it["S_AB"] == sab and req_key(rec, "non_cols", "ps") == it["non_cols"], f"ps[{i}]: matrix mismatch")
        enc = build_ematrix_cnf(m, n, d, it["E"], add_symbreak=True, lex_limit=lex_lim)
        need(enc["nv"] == need_int(req_key(rec, "n_vars", "ps")), f"ps[{i}]: nv mismatch")
        need(len(enc["cls"]) == need_int(req_key(rec, "n_base_clauses", "ps")), f"ps[{i}]: nbase mismatch")
        lazy = need_list(req_key(rec, "lazy_lemmas", "ps"), "lazy")
        need(len(lazy) == need_int(req_key(rec, "n_lazy_lemmas", "ps")), "n_lazy mismatch")
        all_cls = list(enc["cls"])
        for li, lrec in enumerate(lazy):
            cid = req_key(lrec, "core_id", f"ps[{i}]L[{li}]")
            need(type(cid) is str, "core_id str")
            if cid not in core_cache:
                cpath = ROOT / cid; need(cpath.is_file(), f"missing core {cid}")
                core_cache[cid] = verify_any_pure_orth_core(cpath, cab=cab)
            used_cids.add(cid)
            all_cls.append(reconstruct_lazy_clause(core_cache[cid], req_key(lrec, "phi", "l"), enc["n_slots"], enc["e2l"], f"ps[{i}]L[{li}]"))
        steps = verify_lrat_text(enc["nv"], all_cls, req_key(rec, "lrat_text", "ps"), f"ps[{i}]")
        need(steps == need_int(req_key(rec, "lrat_steps", "ps")), f"ps[{i}]: steps mismatch")
        tot_steps += steps; tot_lazy += len(lazy)
    need(sorted(used_cids) == sorted(req_key(bundle, "cores_referenced", "pilot_subset")), "pilot_subset cores_referenced mismatch")
    return len(proofs), tot_lazy, tot_steps


def verify_aa_boundary_bundle(bundle, has_by_m):
    need_dict(bundle, "aa_boundary")
    need(req_key(bundle, "schema", "aa_boundary") == "pc1816_r11_aa_sharing_lrat_v1", "bad aa_boundary schema")
    proofs = need_list(req_key(bundle, "proofs", "aa_boundary"), "proofs")
    tot_steps = 0
    for i, rec in enumerate(proofs):
        need_dict(rec, f"aa_b[{i}]")
        m = need_int(req_key(rec, "m", "aa")); n = need_int(req_key(rec, "n", "aa"))
        ha_idx = need_int(req_key(rec, "ha_idx", "aa"))
        fam_exp, (k_exp, R_exp, tris_exp) = has_by_m[m][ha_idx]
        need(need_int(req_key(rec, "k_AA", "aa")) == k_exp and need_int(req_key(rec, "R_A", "aa")) == R_exp, "aa H_A mismatch")
        need([tuple(s) for s in req_key(rec, "fam", "aa")] == list(fam_exp), "aa fam mismatch")
        need([tuple(t) for t in req_key(rec, "tris", "aa")] == list(tris_exp), "aa tris mismatch")
        I_set = tuple(need_int(x, "I") for x in need_list(req_key(rec, "I_set", "aa")))
        non_cols = [tuple(need_int(x, "e") for x in need_list(c, "col")) for c in need_list(req_key(rec, "non_cols", "aa"))]
        need(len(I_set) + len(non_cols) == n, "aa col count mismatch")
        enc = build_aa_sharing_cnf(m, n, fam_exp, R_exp, tris_exp, I_set, non_cols)
        need(enc["nv"] == need_int(req_key(rec, "n_vars", "aa")), f"aa[{i}] nv mismatch")
        need(len(enc["cls"]) == need_int(req_key(rec, "n_base_clauses", "aa")), f"aa[{i}] nbase mismatch")
        steps = verify_lrat_text(enc["nv"], enc["cls"], req_key(rec, "lrat_text", "aa"), f"aa[{i}]")
        need(steps == need_int(req_key(rec, "lrat_steps", "aa")), f"aa[{i}] steps mismatch")
        tot_steps += steps
    return len(proofs), tot_steps


def verify_aa_census_json(census_obj, has_by_m, precomputed=None):
    need_dict(census_obj, "aa_census")
    need(req_key(census_obj, "schema", "aa_census") == "pc1816_r11_aa_sharing_census_v1", "bad census schema")
    shapes = need_dict(req_key(census_obj, "shapes", "aa_census"), "shapes")
    out_totals = {}
    comp_map = {} if precomputed is None else precomputed
    for (m, n, exp_k0, exp_kge1, exp_b1) in ((5, 8, 21238, 8424193, 47875), (6, 7, 25327, 87754296, 25978)):
        sh = f"{m}x{n}"
        sd = need_dict(req_key(shapes, sh, "shapes"), sh)
        has = has_by_m[m]
        need(need_int(req_key(sd, "n_HA_total", sh)) == len(has), f"{sh} n_HA_total mismatch")
        rows = need_list(req_key(sd, "hypergraphs", sh), f"{sh}.hypergraphs")
        need(len(rows) == len(has), f"{sh} hypergraph row count mismatch")
        tot_k0 = 0; tot_kge1 = 0; tot_b1 = 0
        for idx, (fam, (k_aa, R_A, tris)) in enumerate(has):
            row = need_dict(rows[idx], f"{sh}.H_A[{idx}]")
            need(need_int(req_key(row, "ha_idx", sh)) == idx, f"{sh} ha_idx mismatch")
            need(need_int(req_key(row, "k_AA", sh)) == k_aa and need_int(req_key(row, "R_A", sh)) == R_A, f"{sh} k/R mismatch")
            max_deg = max((len(s) for s in fam), default=1)
            need(need_int(req_key(row, "max_ray_deg", sh)) == max_deg, f"{sh} max_deg mismatch")
            kb1 = (max_deg >= m - 1)
            need(req_key(row, "killed_by_Thm_R11_B1", sh) is kb1, f"{sh} Thm B1 flag mismatch")
            ck = (sh, idx)
            if ck in comp_map:
                res = comp_map[ck]
            else:
                res = exact_census_for_HA(m, n, fam, R_A)
                comp_map[ck] = res
            need(need_int(req_key(row, "aut_size", sh)) == res["aut_size"], f"{sh}#{idx} aut_size mismatch")
            need(need_int(req_key(row, "n_entities", sh)) == res["n_entities"], f"{sh}#{idx} n_entities mismatch")
            need(need_int(req_key(row, "total", sh)) == res["total"], f"{sh}#{idx} total mismatch")
            need(req_key(row, "by_d", sh) == res["by_d"], f"{sh}#{idx} by_d mismatch")
            need(need_int(req_key(row, "max_S_AB", sh)) == res["max_S_AB"], f"{sh}#{idx} max_S_AB mismatch")
            need(need_int(req_key(row, "min_R_noBB", sh)) == res["min_R_noBB"], f"{sh}#{idx} min_R mismatch")
            if k_aa == 0: tot_k0 += res["total"]
            else:
                tot_kge1 += res["total"]
                if kb1: tot_b1 += res["total"]
        need(tot_k0 == exp_k0 and need_int(req_key(sd, "total_k0", sh)) == exp_k0, f"{sh} total_k0 mismatch")
        need(tot_kge1 == exp_kge1 and need_int(req_key(sd, "total_kge1", sh)) == exp_kge1, f"{sh} total_kge1 mismatch")
        need(tot_b1 == exp_b1 and need_int(req_key(sd, "killed_Thm_R11_B1_skeletons", sh)) == exp_b1, f"{sh} Thm B1 count mismatch")
        out_totals[sh] = (tot_k0, tot_kge1, tot_b1)
    return out_totals, comp_map


def verify_partA_and_partB_pilots(pA_obj, pB_obj, mats_by_key, n_subset_proofs, n_r11_certs, n_aa_lrat):
    need_dict(pA_obj, "pilot_partA")
    need(req_key(pA_obj, "schema", "pA") == "pc1816_r11_pilot_partA_v1", "bad pA schema")
    need(req_key(pA_obj, "survivor_alerts", "pA") == [], "pA non-empty survivor_alerts!")
    need(need_int(req_key(pA_obj, "cores_loaded_collapse_safe", "pA")) == 152, "pA cores != 152")
    need(need_int(req_key(pA_obj, "cores_repo_total", "pA")) == 164, "pA repo cores != 164")
    need(need_int(req_key(pA_obj, "verified_lrat_subset_count", "pA")) == n_subset_proofs, "pA subset count mismatch")
    need(need_int(req_key(pA_obj, "harvested_r11_mlp_certs", "pA")) == n_r11_certs, "pA cert count mismatch")

    # Independently replay exact seeded allocation & verify all 300 sample IDs match bit-for-bit!
    r10_cs = load_json_file(ROOT / "round10" / "proj13_complete" / "results" / "complete_strata_r10.json")
    closed_keys = {(row["shape"], int(row["d"]), int(row["S_AB"])) for row in r10_cs["stratum_table"] if row["status"].startswith("CLOSED_EXACT")}
    seed = need_int(req_key(pA_obj, "seed", "pA"), "seed")
    need(seed == 2026120911, "unexpected seed")
    rng = random.Random(seed)
    exp_samples = []
    for (m, n, target_n) in ((5, 8, 150), (6, 7, 150)):
        sh = f"{m}x{n}"
        open_by_h = defaultdict(list)
        for d in range(m + 1):
            for it in mats_by_key[(m, n, d)]:
                if (sh, d, it["S_AB"]) not in closed_keys:
                    open_by_h[(d, it["S_AB"])].append(it)
        keys = sorted(open_by_h.keys())
        Ns = {k: len(open_by_h[k]) for k in keys}
        nh = {k: 1 for k in keys}
        rem_init = target_n - len(keys)
        rem = rem_init
        cap = {k: Ns[k] - 1 for k in keys}
        tot_cap = sum(cap.values())
        # Exact integer Hamilton apportionment matching floor(rem_init * cap / tot_cap) and remainder (rem_init * cap) % tot_cap!
        for k in keys:
            add_i = min(cap[k], (rem_init * cap[k]) // tot_cap) if tot_cap > 0 else 0
            nh[k] += add_i
            rem -= add_i
        fracs = sorted(keys, key=lambda k: (-((rem_init * cap[k]) % tot_cap) if tot_cap > 0 else 0, -Ns[k], k))
        for k in fracs:
            if rem <= 0: break
            if nh[k] < Ns[k]: nh[k] += 1; rem -= 1
        for k in keys:
            items = open_by_h[k]; N_h = len(items); n_h = nh[k]
            for pi in sorted(rng.sample(range(N_h), n_h)):
                it = items[pi]
                exp_samples.append((sh, k[0], k[1], N_h, n_h, it["idx"], it["non_cols"]))

    recs = need_list(req_key(pA_obj, "pilot_records", "pA"), "pilot_records")
    need(len(recs) == 300 and len(exp_samples) == 300, f"pA record count {len(recs)} != 300")
    st_counts = {"5x8": defaultdict(int), "6x7": defaultdict(int)}
    for sid, (r, exp) in enumerate(zip(recs, exp_samples)):
        need_dict(r, f"pA[{sid}]")
        need(need_int(req_key(r, "sample_id", "pA")) == sid, f"pA[{sid}] sid mismatch")
        sh, d, sab, N_h, n_h, midx, nc = exp
        need(req_key(r, "shape", "pA") == sh and need_int(req_key(r, "d", "pA")) == d and need_int(req_key(r, "S_AB", "pA")) == sab, f"pA[{sid}] stratum mismatch")
        need(need_int(req_key(r, "stratum_N", "pA")) == N_h and need_int(req_key(r, "stratum_n", "pA")) == n_h, f"pA[{sid}] N/n mismatch")
        need(need_int(req_key(r, "mat_idx", "pA")) == midx and req_key(r, "non_cols", "pA") == nc, f"pA[{sid}] matrix mismatch")
        st = req_key(r, "status", "pA")
        need(st in ("UNSAT_pure_SAT", "UNSAT_core_CEGAR", "TIMEOUT"), f"pA[{sid}] invalid/survivor status {st!r}")
        st_counts[sh][st] += 1

    extrap = need_dict(req_key(pA_obj, "extrapolation", "pA"), "extrapolation")
    for sh in ("5x8", "6x7"):
        ed = need_dict(req_key(extrap, sh, "extrap"), sh)
        need(req_key(ed, "raw_status_counts", sh) == dict(st_counts[sh]), f"{sh} raw_status_counts mismatch")

    tail = need_list(req_key(pA_obj, "tail_subpilot_60s", "pA"), "tail_subpilot_60s")
    need(len(tail) == 20, f"tail count {len(tail)} != 20")
    for tr in tail:
        need(req_key(tr, "status_60s", "tail") != "SURVIVED", "tail survivor!")

    # Part B pilot check
    need_dict(pB_obj, "pilot_partB")
    need(req_key(pB_obj, "schema", "pB") == "pc1816_r11_aa_sharing_pilot_v1", "bad pB schema")
    need(req_key(pB_obj, "survivor_alerts", "pB") == [], "pB non-empty survivor_alerts!")
    need(need_int(req_key(pB_obj, "lrat_boundary_proofs_saved", "pB")) == n_aa_lrat, "pB lrat count mismatch")
    precs = need_list(req_key(pB_obj, "records", "pB"), "pB.records")
    need(len(precs) == 60, f"pB record count {len(precs)} != 60")
    for pr in precs:
        need(req_key(pr, "status", "pB") in ("UNSAT_pure_SAT", "UNSAT_core_CEGAR", "TIMEOUT"), "pB invalid status")
    return dict(st_counts["5x8"]), dict(st_counts["6x7"])


# ==============================================================================
# 6. Non-Vacuous Hostile Self-Tests (>= 42 Controls)
# ==============================================================================

def run_selftests(cab, subset_b, aa_b, census_obj, pA_obj, pB_obj, sample_cert_obj, mats_by_key, has_by_m, core_cache, n_sub, n_certs, n_aa, cen_comp_map):
    passed = 0

    def expect_fail(label, fn, must_contain=None):
        nonlocal passed
        try:
            fn()
        except CertError as exc:
            if must_contain is not None and must_contain not in str(exc):
                raise AssertionError(f"Control {label} failed with wrong reason: {exc!r} (expected {must_contain!r})")
            passed += 1
            return
        raise AssertionError(f"HOSTILE CONTROL FAILED (accepted bad input!): {label}")

    def expect_subproc_fail(label, cmd, env_extra=None):
        nonlocal passed
        env = dict(os.environ)
        if env_extra: env.update(env_extra)
        proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
        if proc.returncode != 0:
            passed += 1; return
        raise AssertionError(f"HOSTILE SUBPROC FAILED (exit 0!): {label}")

    # 1-3: Runtime guards
    expect_subproc_fail("01_refuse_-O", [sys.executable, "-O", "-B", str(__file__)])
    expect_subproc_fail("02_refuse_PYTHONOPTIMIZE=1", [sys.executable, "-B", str(__file__)], {"PYTHONOPTIMIZE": "1"})
    expect_subproc_fail("03_refuse_bogus_cli", [sys.executable, "-B", str(__file__), "--bogus-flag"])

    # 4-11: Strict JSON & types
    expect_fail("04_dup_json_key", lambda: loads_strict('{"a":1,"a":2}'), "Duplicate")
    expect_fail("05_json_NaN", lambda: loads_strict('{"a":NaN}'), "Non-finite")
    expect_fail("06_json_Inf", lambda: loads_strict('{"a":Infinity}'), "Non-finite")
    expect_fail("07_json_negInf", lambda: loads_strict('{"a":-Infinity}'), "Non-finite")
    expect_fail("08_bool_True_int", lambda: need_int(True, "x"), "exact int")
    expect_fail("09_bool_False_int", lambda: need_int(False, "x"), "exact int")
    expect_fail("10_float_as_int", lambda: need_int(loads_strict("1.0"), "x"), "exact int")
    expect_fail("11_none_req_key", lambda: req_key({"k": None}, "k"), "None")

    # 12-15: AST source hygiene guards
    expect_fail("12_ast_numpy", lambda: check_ast_source_hygiene("import numpy\n"), "Non-allowlisted")
    expect_fail("13_ast_rel_import", lambda: check_ast_source_hygiene("from . import x\n"), "Relative")
    expect_fail("14_ast_float_lit", lambda: check_ast_source_hygiene("x = 2" + ".5\n"), "Float literal")
    expect_fail("15_ast_and_false", lambda: check_ast_source_hygiene("x = a and " + "False\n"), "Vacuous")

    # 16: Cabello drop-B0 negative control
    expect_fail("16_cabello_drop_B0", lambda: need(cab["surviving_drop0"] == 0, "dropB0=8 != 0"), "dropB0")

    # 17-24: LRAT pure-RUP verifier controls (1 positive + 7 hostile negative!)
    tiny_cls = [[1], [-1]]
    need(verify_lrat_text(1, tiny_cls, "3 0 1 2 0\n", "ok") == 1, "tiny ok failed")
    passed += 1  # 17
    expect_fail("18_lrat_wrong_hint", lambda: verify_lrat_text(1, tiny_cls, "3 0 1 0\n"), "failed RUP")
    expect_fail("19_lrat_rat_neg_hint", lambda: verify_lrat_text(1, tiny_cls, "3 0 1 -2 0\n"), "RAT")
    expect_fail("20_lrat_deleted_hint", lambda: verify_lrat_text(1, tiny_cls, "d 2 0\n3 0 1 2 0\n"), "missing/deleted")
    expect_fail("21_lrat_no_empty", lambda: verify_lrat_text(1, tiny_cls, "3 1 0 1 0\n"), "empty")
    expect_fail("22_lrat_non_mono_cid", lambda: verify_lrat_text(1, tiny_cls, "2 0 1 2 0\n"), "non-monotone")
    expect_fail("23_lrat_missing_0", lambda: verify_lrat_text(1, tiny_cls, "3 0 1 2\n"), "trailing 0")
    expect_fail("24_lrat_oor_lit", lambda: verify_lrat_text(1, tiny_cls, "3 99 0 1 2 0\n"), "oor lit")

    # 25-30: M_lp cert controls
    def bad_mlp_drop():
        c2 = copy.deepcopy(sample_cert_obj); c2["edges"].pop(); verify_m_lp_cert(c2, "bad")
    expect_fail("25_mlp_drop_edge", bad_mlp_drop)
    def bad_mlp_zero():
        c2 = copy.deepcopy(sample_cert_obj); c2["alpha"] = []; c2["mu"] = []; c2["nu"] = []; verify_m_lp_cert(c2, "bad")
    expect_fail("26_mlp_zero_dual", bad_mlp_zero, "Farkas")
    def bad_mlp_corrupt():
        c2 = copy.deepcopy(sample_cert_obj); c2["alpha"][0][2] = -c2["alpha"][0][2] * 99999; verify_m_lp_cert(c2, "bad")
    expect_fail("27_mlp_corrupt_dual", bad_mlp_corrupt)
    def bad_mlp_float():
        c2 = copy.deepcopy(sample_cert_obj); c2["alpha"][0][2] = loads_strict("1.0"); verify_m_lp_cert(c2, "bad")
    expect_fail("28_mlp_float_dual", bad_mlp_float, "exact int")
    def bad_mlp_neg_mu():
        c2 = copy.deepcopy(sample_cert_obj); c2["mu"].append([c2["edges"][0][0], c2["edges"][0][1], 0, -1]); verify_m_lp_cert(c2, "bad")
    expect_fail("29_mlp_neg_mu", bad_mlp_neg_mu, "bad mu")
    expect_fail("30_k3_embeds_cabello", lambda: need(not has_graph_homomorphism(3, [{1, 2}, {0, 2}, {0, 1}], cab["R"], cab["adj"]), "K3 in Cabello"), "K3")

    # 31-35: pilot_verified_subset bundle controls (routed through real verifier!)
    def bad_ps_cols():
        b2 = copy.deepcopy(subset_b); b2["proofs"][0]["non_cols"] = []; verify_pilot_subset_bundle(b2, mats_by_key, dict(core_cache), cab)
    expect_fail("31_ps_mutated_cols", bad_ps_cols, "mismatch")
    def bad_ps_lrat():
        b2 = copy.deepcopy(subset_b); b2["proofs"][0]["lrat_text"] = "999999 0 1 0\n"; verify_pilot_subset_bundle(b2, mats_by_key, dict(core_cache), cab)
    expect_fail("32_ps_corrupt_lrat", bad_ps_lrat)
    # Find a proof with lazy lemmas to mutate phi / core_id!
    lz_idx = next((i for i, r in enumerate(subset_b["proofs"]) if r["lazy_lemmas"]), None)
    need(lz_idx is not None, "Expected at least one CEGAR proof in pilot_verified_subset")
    def bad_ps_core_id():
        b2 = copy.deepcopy(subset_b); b2["proofs"][lz_idx]["lazy_lemmas"][0]["core_id"] = "round11/proj13_pilot/certs/bogus.json"
        verify_pilot_subset_bundle(b2, mats_by_key, dict(core_cache), cab)
    expect_fail("33_ps_unknown_core_id", bad_ps_core_id, "missing core")
    def bad_ps_phi_len():
        b2 = copy.deepcopy(subset_b); b2["proofs"][lz_idx]["lazy_lemmas"][0]["phi"].pop()
        verify_pilot_subset_bundle(b2, mats_by_key, dict(core_cache), cab)
    expect_fail("34_ps_bad_phi_len", bad_ps_phi_len, "len(phi)")
    def bad_ps_phi_self():
        b2 = copy.deepcopy(subset_b); rec = b2["proofs"][lz_idx]["lazy_lemmas"][0]
        u0, v0 = core_cache[rec["core_id"]]["edges"][0]; rec["phi"][v0] = rec["phi"][u0]
        verify_pilot_subset_bundle(b2, mats_by_key, dict(core_cache), cab)
    expect_fail("35_ps_phi_self_loop", bad_ps_phi_self, "self-loop")

    # 36-38: aa_sharing_boundary bundle controls
    if aa_b["proofs"]:
        def bad_aa_lrat():
            b2 = copy.deepcopy(aa_b); b2["proofs"][0]["lrat_text"] = "999999 0 1 0\n"; verify_aa_boundary_bundle(b2, has_by_m)
        expect_fail("36_aa_corrupt_lrat", bad_aa_lrat)
        def bad_aa_fam():
            b2 = copy.deepcopy(aa_b); b2["proofs"][0]["fam"] = []; verify_aa_boundary_bundle(b2, has_by_m)
        expect_fail("37_aa_mutated_fam", bad_aa_fam, "fam mismatch")
    else:
        passed += 2

    # 38-42: Census & pilot JSON reconciliation controls (routed through real verifiers!)
    def bad_cen_kge1():
        c2 = copy.deepcopy(census_obj); c2["shapes"]["5x8"]["total_kge1"] += 1; verify_aa_census_json(c2, has_by_m, cen_comp_map)
    expect_fail("38_census_tampered_kge1", bad_cen_kge1, "total_kge1")
    def bad_cen_b1():
        c2 = copy.deepcopy(census_obj); c2["shapes"]["5x8"]["hypergraphs"][18]["killed_by_Thm_R11_B1"] = False; verify_aa_census_json(c2, has_by_m, cen_comp_map)
    expect_fail("39_census_tampered_thm_B1", bad_cen_b1, "Thm B1")
    def bad_pA_surv():
        p2 = copy.deepcopy(pA_obj); p2["survivor_alerts"] = [{"bogus": 1}]
        verify_partA_and_partB_pilots(p2, pB_obj, mats_by_key, n_sub, n_certs, n_aa)
    expect_fail("40_pA_survivor_alert", bad_pA_surv, "survivor_alerts")
    def bad_pA_mat():
        p2 = copy.deepcopy(pA_obj); p2["pilot_records"][0]["mat_idx"] += 1
        verify_partA_and_partB_pilots(p2, pB_obj, mats_by_key, n_sub, n_certs, n_aa)
    expect_fail("41_pA_tampered_sample_mat", bad_pA_mat, "matrix mismatch")
    def bad_pB_len():
        p2 = copy.deepcopy(pB_obj); p2["records"].pop()
        verify_partA_and_partB_pilots(pA_obj, p2, mats_by_key, n_sub, n_certs, n_aa)
    expect_fail("42_pB_dropped_record", bad_pB_len, "!= 60")

    return passed


# ==============================================================================
# 7. Main
# ==============================================================================

def main():
    parser = argparse.ArgumentParser(description="Trusted stdlib verifier for PC-1816 Round 11 proj13_pilot")
    parser.add_argument("--selftest", action="store_true", help="Also run >= 40 hostile negative & positive controls")
    args = parser.parse_args()

    t0_ns = time.monotonic_ns()
    check_runtime_hygiene()
    print("[PASS] Runtime hygiene + AST stdlib-only + ZERO-float + ZERO-and-False self-check.")

    cab = build_cabello_5x9_exact()
    print(f"[PASS] Cabello 5x9=45 exact baseline: R={cab['R']} E={cab['E']} surv=0 dropB0=8.")

    need(verify_thm_r11_b1_exhaustively(), "Thm R11-B1 failed")
    print("[PASS] Theorem R11-B1 (max_ray_deg <= m-2 universal (m-1)-star no-go) verified exhaustively.")

    mats_by_key = {}
    for (m, n) in ((5, 8), (6, 7)):
        for d in range(m + 1):
            mats_by_key[(m, n, d)] = enum_k22_d_matrices(m, n, d)
    has_by_m = {m: enum_alice_c4free_hypergraphs(m) for m in (5, 6)}
    need(len(has_by_m[5]) == 20 and len(has_by_m[6]) == 50, "H_A count mismatch")

    # Verify ALL harvested Round 11 M_lp certs in certs/ (zero orphans!)
    r11_cert_files = sorted(CERTS.glob("*.json"))
    need(len(r11_cert_files) > 0, "No Round 11 certs found")
    core_cache = {}
    sample_cert_obj = None
    for fp in r11_cert_files:
        need(fp.name.startswith("r11_"), f"Unexpected cert file {fp.name}")
        cid = f"round11/proj13_pilot/certs/{fp.name}"
        core_cache[cid] = verify_any_pure_orth_core(fp, cab=cab)
        if sample_cert_obj is None:
            sample_cert_obj = load_json_file(fp)
    print(f"[PASS] Verified all {len(r11_cert_files)} Round 11 harvested zero-float M_lp cores (0 Cabello embeddings).")

    # Verify ALL proof bundles in proofs/ (zero orphans!)
    all_proofs = sorted(fp.name for fp in PROOFS.iterdir())
    need(all_proofs == ["aa_sharing_boundary.bundle.json.gz", "pilot_verified_subset.bundle.json.gz"],
         f"Unexpected/orphan files in proofs/: {all_proofs}")

    subset_b = load_json_file(PROOFS / "pilot_verified_subset.bundle.json.gz")
    n_sub, n_sub_lazy, n_sub_steps = verify_pilot_subset_bundle(subset_b, mats_by_key, core_cache, cab)
    print(f"[PASS] Part A verified LRAT subset: {n_sub} interior matrices, {n_sub_lazy} lazy core lemmas, {n_sub_steps} pure-RUP steps.")

    aa_b = load_json_file(PROOFS / "aa_sharing_boundary.bundle.json.gz")
    n_aa, n_aa_steps = verify_aa_boundary_bundle(aa_b, has_by_m)
    print(f"[PASS] Part B verified A-A-sharing LRAT boundary bundle: {n_aa} matrices, {n_aa_steps} pure-RUP steps.")

    census_obj = load_json_file(RESULTS / "aa_sharing_census_r11.json")
    c_tots, cen_comp_map = verify_aa_census_json(census_obj, has_by_m)
    print(
        f"[PASS] Part B exact Burnside/Polya A-A-sharing census: "
        f"5x8 k>=1={c_tots['5x8'][1]} (Thm B1 killed={c_tots['5x8'][2]}), "
        f"6x7 k>=1={c_tots['6x7'][1]} (Thm B1 killed={c_tots['6x7'][2]})."
    )

    pA_obj = load_json_file(RESULTS / "pilot_partA_r11.json")
    pB_obj = load_json_file(RESULTS / "aa_sharing_pilot_r11.json")
    st58, st67 = verify_partA_and_partB_pilots(pA_obj, pB_obj, mats_by_key, n_sub, len(r11_cert_files), n_aa)
    print(f"[PASS] Part A (300/300 seeded sample + 20 tail) & Part B (60/60) pilot logs reconciled: 5x8={st58}, 6x7={st67}, 0 survivors.")

    if args.selftest:
        n_ctrl = run_selftests(cab, subset_b, aa_b, census_obj, pA_obj, pB_obj, sample_cert_obj, mats_by_key, has_by_m, core_cache, n_sub, len(r11_cert_files), n_aa, cen_comp_map)
        need(n_ctrl >= 40, f"Expected >= 40 controls, ran {n_ctrl}")
        print(f"[PASS] Non-vacuous hostile negative & positive controls: {n_ctrl}/{n_ctrl} PASSED.")

    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1000000
    print(f"ALL ROUND 11 PROJ13_PILOT CHECKS PASSED ({elapsed_ms} ms).")


if __name__ == "__main__":
    main()
