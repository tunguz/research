#!/usr/bin/env python3
"""Reproduce the finite checks and optionally build the paper. Python 3.9+."""

import argparse
import csv
import hashlib
import re
import subprocess
import sys
from fractions import Fraction
from math import comb
from pathlib import Path
from zipfile import ZipFile


ROOT = Path(__file__).resolve().parent
TEX = ROOT / "LaTeX"
ARCHIVE = ROOT / "Submission" / "ordinary-coefficient-source.zip"
BUILD = ROOT / "build"


def check_files():
    manifest = (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    for entry in manifest:
        expected, name = entry.split("  ", 1)
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Checksum mismatch for {name}")
    with ZipFile(ARCHIVE) as archive:
        files = {"README.md", "main.tex", "check_certificate.py"}
        if sorted(archive.namelist()) != sorted(files):
            raise ValueError("Unexpected source archive contents")
        for name in sorted(files):
            if archive.read(name) != (TEX / name).read_bytes():
                raise ValueError(f"Source archive mismatch for {name}")
    print(f"Verified {len(manifest)} checksums and the three archived source files.")


def check_printed_tables(cert):
    """Compare the Section 5 table entries to the verified rational calculations."""
    source = (TEX / "main.tex").read_text(encoding="utf-8")

    def rows(label):
        table = source.split(r"\label{" + label + "}", 1)[1]
        body = table.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
        return [tuple(Fraction(cell.strip().strip("$")) if cell.strip() != "---" else None
                      for cell in row.split("&"))
                for row in body.split(r"\\") if row.strip()]

    minima = [node[:4] + values + (None,) * (5 - len(values))
              for node, values in zip(cert.NODES[1:-1], cert.MINIMA)]
    margins = [(left[0], right[0], left[4], *values)
               for left, right, values in zip(cert.NODES, cert.NODES[1:], cert.MARGINS)]
    if rows("sec:certificate") != minima or rows("sec:tangents") != margins:
        raise ValueError("The printed Section 5 tables disagree with the calculation")
    print("Both tables in the manuscript agree with the verifier.")


def export_weights(cert):
    """Export Figure 1 in exact fractions and the paper's rounded plot coordinates."""
    BUILD.mkdir(exist_ok=True)
    target = BUILD / "figure-1.csv"
    n, j, y = 64, 162, Fraction(1, 3)
    index = (n*y) // (1-y)
    li_total, wang_total = Fraction(0), Fraction(0)
    with target.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(("k", "li_weight", "wang_weight", "ordinary_weight",
                         "li_cdf", "wang_cdf", "ordinary_cdf",
                         "li_plot_thousandths_pt", "wang_plot_thousandths_pt"))
        for k in range(52):
            d = comb(n+k-1, k)
            li = d*(1-y)**n*y**k
            wang = Fraction(d*cert.mixed_coefficient(n, 4*n-2*k, j), comb(6*n, j))
            li_total += li
            wang_total += wang
            writer.writerow((k, li, wang, int(k == index), li_total, wang_total,
                             int(k >= index), round(116000*li_total), round(116000*wang_total)))
    print("Wrote build/figure-1.csv.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="also typeset build/main.pdf with Tectonic")
    parser.add_argument("--data", action="store_true", help="also export the exact weights for Figure 1")
    args = parser.parse_args()
    check_files()
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(TEX))
    import check_certificate as cert

    cert.certificate()
    cert.finite_prescription()
    cert.examples()
    cert.figure()
    check_printed_tables(cert)
    if args.data:
        export_weights(cert)
    if args.build:
        BUILD.mkdir(exist_ok=True)
        subprocess.run(["tectonic", "--keep-logs", "-o", str(BUILD), "main.tex"],
                       cwd=TEX, check=True)
        print("Built build/main.pdf.")
    print("All reproduction checks passed.")


if __name__ == "__main__":
    main()
