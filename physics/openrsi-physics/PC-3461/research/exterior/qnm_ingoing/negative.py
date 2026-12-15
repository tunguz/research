"""Rebuild the negative-amplitude GNC control with the existing outward solver."""
from pathlib import Path
import sys
import csv
import numpy as np

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'outward'))
from archive import Archive, build, profile
from outward_checks import moments


if __name__=='__main__':
    rows=[]
    t=-.1
    profile(t,HERE)
    for n in (28,20):
        path=HERE/f"solution_{t}_{n}.npz"
        data=build(t,n)
        np.savez_compressed(path,**data)
        m=Archive(data,nq=60)
        print(n,'seams',m.seams())
        for r in [1.,2.,5.,128.,1e3,1e4,1e5,1e6]:
            row=moments(m,r)
            rows.append(row)
            print(n,r,row['meanN'],row['meanQ'],row['q4'],m.check(r))
        with (HERE/'moments.csv').open('w') as f:
            w=csv.DictWriter(f,rows[0].keys(),lineterminator='\n')
            w.writeheader()
            w.writerows(rows)
