"""Extra profiles for Fourier-sector and tilted order-zero BF tests."""
from multiprocessing import Pool
from backgrounds import HERE, generate, save

def tasks():
    for n in (80, 64, 48):
        for s in ('0.12', '0.09096', '0.09097'):
            yield (f'n0_s{s}_N{n}',0,'1',s,n)
        for t in ('4', '6', '3.61866', '3.61868', '10.4288', '10.4289', '12'):
            yield (f'n1_{t}_N{n}',1,t,'0',n)
    for i in range(1,25):
        t = f'{i/2:g}'
        yield (f'n1_{t}_N40',1,t,'0',40)
    for i in range(1,13):
        s = f'{i/100:g}'
        yield (f'n0_s{s}_N48',0,'1',s,48)

if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs', type=int, default=4)
    data = {}
    with Pool(ap.parse_args().jobs) as pool:
        for key,row in pool.imap_unordered(generate, list(dict.fromkeys(tasks()))):
            print(key,row['E'],row['K_drift'],flush=True)
            data[key] = row
    save(data, HERE / 'fourier_profiles.json')
