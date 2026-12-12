"""Replay a conditional moment dual for the 46-zero game using integer matrices."""
from fractions import Fraction
import json
from pathlib import Path

from verify import psd_rank, require

HERE = Path(__file__).resolve().parent


def coeffs(setting, outcome):
    i = 2*setting+1
    return (((i,1),), ((i+1,1),), ((0,1),(i,-1),(i+1,-1)))[outcome]


def sym_add(matrix, u, v, weight):
    # Add weight*(uv^T+vu^T). The whole matrix has denominator 2D.
    for i,a in u:
        for j,b in v:
            matrix[i][j] += weight*a*b
            matrix[j][i] += weight*a*b


def main():
    game = json.loads((HERE/"gram.json").read_text())
    zeros = set(map(tuple,game["zeros"]))
    doc = json.loads((HERE/"conditional.json").read_text())
    den, shift = doc["denominator"], doc["shift_units"]
    require(type(den) is int and den>0 and type(shift) is int and shift>=0,"scales")
    require(all(type(x) is int and x>=0 for r in doc["nonnegative"] for x in r),"negative multiplier")
    block_count = 0
    trace_cap = 0
    for party,n,m in (("A",5,6),("B",6,5)):
        data = doc[party]
        size = 2*n+1
        trace_cap += m*(n+1)
        for j in range(m):
            for b in range(3):
                if j:
                    common = data["common"][j-1]
                    matrix = [[2*x for x in row] for row in common]
                else:
                    matrix = [[-2*sum(c[i][k] for c in data["common"]) for k in range(size)]
                              for i in range(size)]
                    matrix[0][0] += 2*data["norm"]
                for i in range(size):
                    matrix[i][i] += 2*shift
                orth = iter(data["orth"][3*j+b])
                for i in range(n):
                    for a in range(3):
                        for c in range(a):
                            sym_add(matrix, coeffs(i,a), coeffs(i,c), next(orth))
                for i in range(n):
                    for a in range(3):
                        if party=="A":
                            y,x = 3*j+b,3*i+a
                            weight = (den*int((i,a,j,b) in zeros) + doc["cross"][y][x]
                                      - doc["nonnegative"][y][x])
                        else:
                            weight = -doc["cross"][3*i+a][3*j+b]
                        sym_add(matrix, coeffs(i,a), ((0,1),), weight)
                require(all(type(v) is int for row in matrix for v in row) and
                        all(matrix[i][k]==matrix[k][i] for i in range(size) for k in range(size)),
                        "invalid conditional matrix")
                require(psd_rank(matrix)==size,"dual not positive definite after shift")
                block_count += 1
    lower = Fraction(-doc["A"]["norm"]-doc["B"]["norm"]-trace_cap*shift,den)
    require(lower>0 and trace_cap==71 and block_count==33,"quantum lower bound failed")
    print(f"Quantum sum of the 46 forbidden probabilities is at least {lower}. "
          f"Checked all {block_count} positive-definite dual blocks; total trace bound {trace_cap}.")


if __name__=="__main__":
    main()
