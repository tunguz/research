# Numerical study of the two-saddle itinerary at E = 1/25

The measurements concern one family of symmetric periodic orbits and the
asymmetric orbits found inside the certificate’s two-saddle itinerary. The model-based period estimate near 325 at
`E = 1/25` applies to that itinerary. The scans and fit leave the existence
of other 200-box certificates at this energy open.

The scripts use the 113-bit search map in `../hh30-search/search/map.so`.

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

`results/` holds the orbit tables. At `E = 1/25` the symmetric shooting
search sampled `N = 196–203` and `276–335`. The rotated loop periods quoted
below are one less than the tables’ `N` column.

## Results

| | E = 0.0460527475 | E = 1/25 |
|---|---|---|
| Saddle exponent per return | 0.27525 | 0.22039 |
| Splitting amplitude (action units) | 6.70979 × 10⁻¹⁵ (archived: 6.70979 × 10⁻¹⁵) | 1.1152 × 10⁻¹⁸ (model: 1.112 × 10⁻¹⁸) |
| First sampled loop period with residue above 0.25 | 180 | 300 |
| Sampled loop period with residue near 1 | 194 | 318 (precision limited) |
| Residue of the period-199 / period-200 loop orbits | +3.9 / −0.60 | 3.9 × 10⁻¹² / 4.8 × 10⁻⁶ |
| Certificate's own orbits (residue, multiplier) | −4.39 (19.5), −9.66 (40.6) | comparable stage estimated near period 325 |

At the public frontier energy E = 1151319/25000000 the same measurements give: splitting 6.709894 × 10⁻¹⁵ (archived: the same to
seven digits), the same residue landmarks (`results/orbits_E0.04605276.json`), and multipliers 19.5 and 40.6 for the
periodic orbits inside the frontier certificate's 199- and 200-cycles.

Past period about 317 at E = 1/25 the residues are limited by the 113-bit arithmetic (errors of order 1);
the positions of the orbits are still reliable.
