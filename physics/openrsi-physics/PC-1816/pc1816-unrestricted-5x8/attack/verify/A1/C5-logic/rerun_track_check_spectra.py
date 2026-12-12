#!/usr/bin/env python3
"""Re-run the track's check_spectra.py WITHOUT writing into the track folder.

Loads attack/state/inequalities/check_spectra.py as a module (its SAVED path is fixed at
import time and points at nonmax/results/greedy_rich.json), then redirects its global HERE
to this folder so that main() writes results/spectra.json HERE.  Then compares the 'saved'
block with the track's stored results/spectra.json.  Run with python -B (no .pyc files).
"""
import importlib.util
import json
import os
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
TRACK = os.path.join(ROOT, 'attack', 'state', 'inequalities')


def main():
    spec = importlib.util.spec_from_file_location('track_check_spectra', os.path.join(TRACK, 'check_spectra.py'))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    print('track SAVED path:', os.path.abspath(mod.SAVED))
    mod.HERE = HERE
    mod.main()
    mine = json.load(open(os.path.join(HERE, 'results', 'spectra.json')))
    theirs = json.load(open(os.path.join(TRACK, 'results', 'spectra.json')))
    keys = ['n', 'excluded_by_i', 'excluded_by_L', 'excluded_by_ii_m13', 'excluded_by_i_not_L',
            'excluded_by_L_not_i', 'max_s1_over_s3']
    same = {k: mine['saved'][k] == theirs['saved'][k] for k in keys}
    rows_same = mine['saved']['rows'] == theirs['saved']['rows']
    print('saved-block keys identical to track file:', same, 'rows identical:', rows_same)


if __name__ == '__main__':
    main()
