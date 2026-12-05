# Can a 200-box certificate reach E = 1/25?

Numerical check (not a proof) of how long a covering loop must be at lower energy. All scripts use the
113-bit search map in `../hh30-search/search/map.so` and run from anywhere:

```sh
../hh30-search/.venv/bin/python split.py
```

| Script | What it does | Time |
|---|---|---|
| `split.py` | Measures the separatrix splitting directly on the reversor-symmetric connection, at 0.0460527475 and at 1/25 | 35 s |
| `orbits.py E lo hi step out.json` | Finds the symmetric periodic orbit of each period circling the separatrix loop, its residue, and the period of its 120°-rotated copy (the loop the certificate uses) | about 2 min per 60 periods at 0.046, 5 min at 0.04 (30 processes) |
| `certorbits.py` | Finds the actual periodic orbits inside the submitted certificate's 199- and 200-cycles | 1 min |
| `certorbits_search.py CERT.json L` | Same search from many starting boxes, for any certificate and cycle length (used for the public frontier certificate) | 1 to 5 min |
| `certcheck.py` | Tests whether those are the symmetric orbits (they are not; they are asymmetric partners) | 10 s |
| `scan.py E N...` | Sign pattern used to locate orbits on both sides of the separatrix | 1 min |
| `model.py` | Box count versus energy from the calibrated splitting law | 30 s |

`results/` holds the orbit tables used below. Periods are quoted in the certificate's loop, which is one less
than the `N` column of the tables.

## Results

| | E = 0.0460527475 | E = 1/25 |
|---|---|---|
| Saddle exponent per return | 0.27525 | 0.22039 |
| Splitting amplitude (action units) | 6.70979 × 10⁻¹⁵ (archived: 6.70979 × 10⁻¹⁵) | 1.1152 × 10⁻¹⁸ (model: 1.112 × 10⁻¹⁸) |
| Loop orbit residue first exceeds 0.25 at period | 180 | 300 |
| Loop orbit residue peaks at 1 at period | 194 | 318 |
| Residue of the period-199 / period-200 loop orbits | +3.9 / −0.60 | 3.9 × 10⁻¹² / 4.8 × 10⁻⁶ |
| Certificate's own orbits (residue, multiplier) | −4.39 (19.5), −9.66 (40.6) | equivalent stage at period about 325 |

At the public frontier energy E = 1151319/25000000 the same measurements give: splitting 6.709894 × 10⁻¹⁵ (archived: the same to
seven digits), the same residue landmarks (`results/orbits_E0.04605276.json`), and multipliers 19.5 and 40.6 for the
periodic orbits inside the frontier certificate's 199- and 200-cycles.

Past period about 317 at E = 1/25 the residues are limited by the 113-bit arithmetic (errors of order 1);
the positions of the orbits are still reliable.
