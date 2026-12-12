"""Propose cell-specific cliques and integer word multipliers; replay in verify_cells.py."""

import argparse
from pathlib import Path
from collections import Counter
import gzip
from itertools import combinations
import json

import highspy
import numpy as np
from scipy.sparse import csr_matrix

from verify_cells import ROUND, GRID, CENTER, WEIGHT, affine, box_max, children, outer_box

# Split a broad diagonal direction first, then alternate real and imaginary
# coherences. Each elementary sign split passes through I/3.
ORDER = (0, 3, 4, 7, 1, 2, 5, 6)
TARGET = 20


def clique(edges, pairs):
    adj = [0] * 729
    for a, b in pairs[edges].tolist():
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    result = []
    for root in sorted(range(729), key=lambda v: adj[v].bit_count(), reverse=True)[:64]:
        words = [root]
        remaining = adj[root]
        while remaining:
            rest = remaining
            scores = []
            while rest:
                low = rest & -rest
                rest -= low
                v = low.bit_length() - 1
                scores.append(((adj[v] & remaining).bit_count(), v))
            v = max(scores)[1]
            words.append(v)
            remaining &= adj[v]
        if len(words) > len(result):
            result = words
    return sorted(result)


class Search:
    def __init__(self):
        coords = json.loads((ROUND / "marginals/bounds.json").read_text())["coordinates"]
        self.region = outer_box(coords)
        cuts = json.loads((ROUND / "marginals/cuts.json").read_text())["cuts"]
        self.rows = [affine(h) for _, h in cuts]
        # The 18 extremal LPs and the norm certificate select a small subset
        # of necessary inequalities. Dropping the remaining cuts enlarges cells.
        ids = {i for sides in coords.values() for cert in sides.values() for i, _ in cert["dual"]}
        for i, j, _ in json.loads((ROUND / "marginals/radius.json").read_text()):
            ids.update((i, j))
        self.ids = sorted(ids)
        cuts = np.asarray([self.rows[i] for i in self.ids], dtype=float) / 1e8
        matrix = csr_matrix(cuts[:, 1:])
        self.model = highspy.Highs()
        self.model.setOptionValue("output_flag", False)
        self.model.setOptionValue("threads", 1)
        self.model.setOptionValue("simplex_strategy", 4)
        self.cols = np.arange(8, dtype=np.int32)
        self.model.addVars(8, np.full(8, -1.0), np.ones(8))
        self.model.addRows(
            len(cuts),
            -cuts[:, 0],
            np.full(len(cuts), highspy.kHighsInf),
            matrix.nnz,
            matrix.indptr,
            matrix.indices,
            matrix.data,
        )
        bank = json.loads(gzip.decompress((ROUND / "pairs/bank.json.gz").read_bytes()))["pairs"]
        self.pairs = np.array([[a, b] for a, b, _ in bank])
        self.ids_by_pair = {(a, b): j for j, (a, b, _) in enumerate(bank)}
        self.pair_rows = [affine(h) for _, _, h in bank]
        self.H = np.array(self.pair_rows, dtype=float) / 1e8
        self.witnesses = []
        self.witness_ids = {}
        self.hist = Counter()

    def solve(self, objective):
        self.model.changeColsCost(8, self.cols, -objective)
        self.model.run()
        if self.model.getModelStatus() != highspy.HighsModelStatus.kOptimal:
            raise ValueError("unable to propose a feasible LP extreme point")
        return self.model.getSolution()

    def propose(self, region):
        box = np.array(region) / GRID
        self.model.changeColsBounds(8, self.cols, box[:, 0], box[:, 1])
        rng = np.random.default_rng(1816)
        directions = np.vstack((np.eye(8), -np.eye(8), rng.standard_normal((36, 8))))
        vertices = np.array([self.solve(v).col_value for v in directions])
        # Sampling only proposes a graph. Every retained edge must also pass
        # a separate maximization and an exact integer check on the whole cell.
        potential = np.max(self.H[:, 1:] @ vertices.T + self.H[:, 0, None], axis=1) < -1e-8
        proofs = {}
        for _ in range(30):
            words = clique(potential, self.pairs)
            if len(words) < TARGET:
                break
            bad = []
            for edge in combinations(words, 2):
                k = self.ids_by_pair[edge]
                if k in proofs:
                    continue
                row = self.pair_rows[k]
                if box_max(row, region) < 0:
                    proofs[k] = ()
                    continue
                sol = self.solve(self.H[k, 1:])
                dual = tuple(
                    (self.ids[j], int(round(w * WEIGHT)))
                    for j, w in enumerate(sol.row_dual)
                    if w > 0.5 / WEIGHT
                )
                combined = [WEIGHT * v for v in row]
                for i, w in dual:
                    combined = [q + w * v for q, v in zip(combined, self.rows[i])]
                if box_max(combined, region) < 0:
                    proofs[k] = dual
                else:
                    potential[k] = False
                    bad.append(sol.col_value)
            if not bad:
                return words, proofs
            potential &= (
                np.max(self.H[:, 1:] @ np.array(bad).T + self.H[:, 0, None], axis=1) < -1e-8
            )
        return None

    def visit(self, region, depth):
        result = self.propose(region)
        if result:
            words, proofs = result
            edges = []
            for a, b in combinations(words, 2):
                witness = (a, b, proofs[self.ids_by_pair[a, b]])
                if witness not in self.witness_ids:
                    self.witness_ids[witness] = len(self.witnesses)
                    self.witnesses.append(witness)
                edges.append(self.witness_ids[witness])
            self.hist[len(words)] += 1
            return {"words": words, "edges": edges}
        axis = ORDER[depth % 8]
        low, high = region[axis]
        threshold = CENTER[axis] if depth < 8 else (low + high) // 2
        left, right = children(region, axis, threshold)
        return {
            "split": [axis, threshold],
            "left": self.visit(left, depth + 1),
            "right": self.visit(right, depth + 1),
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="destination for the proposed gzip certificate")
    output = parser.parse_args().output
    search = Search()
    tree = search.visit(search.region, 0)
    doc = {
        "minimum": min(search.hist),
        "leaves": sum(search.hist.values()),
        "tree": tree,
        "witnesses": search.witnesses,
    }
    output.write_bytes(gzip.compress(json.dumps(doc, separators=(",", ":")).encode(), mtime=0))
    print(
        "Cell clique sizes and counts:",
        sorted(search.hist.items()),
        "witnesses:",
        len(search.witnesses),
    )


if __name__ == "__main__":
    main()
