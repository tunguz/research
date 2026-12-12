#!/usr/bin/env python3
"""Verify an exact separator for a set of Cabello Alice words, for arbitrary Bob POVMs."""
import argparse
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
import sys


def projective_module(directory):
    sys.path.insert(0, str(directory.resolve()))
    import verify
    return verify


def sum_pairs(pairs):
    real = imag = 0
    for a, b in pairs:
        real += a
        imag += b
    return real, imag


def hermitian_form(left, right, coefficients, algebra):
    h = [[(0, 0) for j in range(3)] for i in range(3)]
    for i in range(3):
        h[i][i] = coefficients[i], 0
    for n, (i, j) in enumerate(combinations(range(3), 2)):
        k = 3 + 2*n
        h[i][j] = coefficients[k], coefficients[k+1]
        h[j][i] = algebra.conjugate(h[i][j])
    return sum_pairs(algebra.multiply(algebra.multiply(algebra.conjugate(left[i]), h[i][j]), right[j])
                     for i in range(3) for j in range(3))


def basis_for_plane(a, algebra):
    axes = [tuple((int(i == j), 0) for i in range(3)) for j in range(3)]
    # Choose a coordinate axis which is not parallel to a.
    first = next(e for e in axes if algebra.canonical(e) != a)
    u = algebra.perpendicular(a, first)
    return u, algebra.perpendicular(a, u)


class Geometry:
    def __init__(self, projective, game_path):
        self.algebra = projective_module(projective)
        A, B = self.algebra.read_game(game_path)
        self.words = list(product(*A))
        self.alice = sorted(set().union(*A))
        special = {self.algebra.perpendicular(a, b) for a, b in combinations(self.alice, 2)}
        self.special = sorted(special)
        self.planes = [basis_for_plane(a, self.algebra) for a in self.alice]
        hit = {a: sum(1 << i for i, word in enumerate(self.words) if a in word) for a in self.alice}
        self.plane_masks = [hit[a] for a in self.alice]
        by_special = {r: self.algebra.union(hit[a] for a in self.alice if self.algebra.orthogonal(a, r))
                      for r in self.special}
        self.special_masks = [by_special[r] for r in self.special]
        self.original_masks = [by_special[b[0]] & by_special[b[1]] & by_special[b[2]] for b in B]
        self.private_words = [i for i in range(len(self.words)) if sum(m >> i & 1 for m in self.original_masks) == 1]
        assert len(self.special) == 69 and len(self.private_words) == 72

    def generator_indices(self, indices):
        """A generator gets a bit iff every target word admits that generator."""
        word_mask = sum(1 << i for i in indices)
        ray_ids = [j for j, m in enumerate(self.special_masks) if m & word_mask == word_mask]
        plane_ids = [j for j, m in enumerate(self.plane_masks) if m & word_mask == word_mask]
        return ray_ids, plane_ids

    def validate(self, words, coefficients):
        if not isinstance(words, list) or not words or any(type(i) is not int or not 0 <= i < 243 for i in words):
            raise ValueError('words must be a nonempty list of distinct zero-based Alice indices 0..242')
        if len(set(words)) != len(words):
            raise ValueError('duplicate word')
        if len(coefficients) != 9 or any(type(v) is not int and not isinstance(v, str) for v in coefficients):
            raise ValueError('H requires nine exact rational coefficients as integers or strings')
        h = [Fraction(v) for v in coefficients]
        trace = sum(h[:3])
        if trace >= 0:
            raise ValueError('trace(H) must be negative')
        ray_ids, plane_ids = self.generator_indices(words)
        form = lambda a,b: hermitian_form(a, b, h, self.algebra)
        for i in ray_ids:
            r = self.special[i]
            x, y = form(r, r)
            if y or x < 0:
                raise ValueError(f'negative quadratic value on special ray {i}')
        for i in plane_ids:
            a, b = self.planes[i]
            x, xi = form(a, a)
            z, zi = form(b, b)
            c, d = form(a, b)
            if xi or zi or x < 0 or z < 0 or x*z < c*c + 3*d*d:
                raise ValueError(f'compression of H to plane {i} is not positive semidefinite')
        return {'word_count':len(words), 'special_rays':len(ray_ids), 'whole_planes':len(plane_ids),
                'trace':str(trace), 'one_setting_excluded':True}


def main():
    local = Path(__file__).resolve().parents[1] / 'projective'
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('certificate',type=Path)
    p.add_argument('--projective',type=Path, default=local, help='directory with the packaged projective verifier and control')
    args = p.parse_args()
    g = Geometry(args.projective, args.projective / 'control-game.json')
    doc = json.loads(args.certificate.read_text())
    print(json.dumps(g.validate(doc['words'], doc['H']), indent=2))


if __name__ == '__main__':
    main()
