"""Generate the independent order-one scan and the BF witness backgrounds."""
from pathlib import Path
from multiprocessing import Pool
from backgrounds import generate, save

HERE = Path(__file__).resolve().parent
TASKS = [(64, '-6'), (48, '-6'), (32, '-6'), (80, '-6'),
         (64, '-5.63180'), (64, '-5.63182'), (64, '-8'),
         (48, '-5.63180'), (48, '-5.63182'), (48, '-8')]
TASKS += [(40, f'{-i/2:g}') for i in range(1, 17)]


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=3)
    args = parser.parse_args()
    out = {}
    with Pool(args.jobs) as pool:
        for key, row in pool.imap_unordered(
                generate, [(f'n1_{t}_N{n}', 1, t, '0', n) for n, t in TASKS]):
            print(key, row['E'], row['K_drift'], flush=True)
            out[key] = row
    save(out, HERE / 'audit_profiles.json')
