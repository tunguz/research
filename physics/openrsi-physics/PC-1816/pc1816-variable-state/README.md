# PC-1816 · Variable shared state

**Result.** Any shared two-qutrit state, Cabello’s five fixed Alice measurements, and eight arbitrary finite Bob POVMs admit a deterministic classical response on the quantum support. Cabello’s published maximally entangled strategy with nine Bob settings attains the minimum over states.

Read [the proof](PROOF.md). The shortest complete replay is `python3 verify_short.py`. It verifies the [2,504-byte certificate](certificates/short.json) and the nine-setting upper witness. To run this and all the cross-checks, use the command below from this directory. The kit is self-contained and requires only Python 3.9 or later with assertions enabled.

```sh
python3 replay.py
```

To save all seven results, use a fresh file path.

```sh
python3 replay.py --receipt ../my-variable-state-replay.json
```

## Individual checks

| Computation | Command from this directory |
| --- | --- |
| Short direct proof | `python3 verify_short.py` |
| Known five-by-nine upper witness | `python3 projective/verify.py` |
| 36 inequalities and the exact upper bound on purity | `python3 check_purity_cap.py` |
| Same bound from the signed Fourier coordinates | `python3 independent/check_cap_from_coordinates.py .` |
| 7,199 separators and 1,026,802 targets | `python3 check_ball.py . certificates/purity-separators.json 6/19 --open` |
| Independent word-first search at the required purity | `python3 independent/word_first.py . certificates/purity-separators.json 661/1800` |
| Alternative proof using a common reduced state directly | `python3 independent/verify_common_state.py --kit .` |

For check_ball.py, 6/19 is the squared Frobenius radius for 3G−I. In terms of the trace-one marginal G, the cutoff is Tr(G²) < 7/19. The word-first replay accepts the actual purity and includes its endpoint. The single-word purity test shows every potential perfect game requires purity at most 661/1800, strictly within the independently certified range.

Every real or imaginary matrix component uses exact rational or integer arithmetic. The representation for a separating matrix is the nine integers `[h00,h11,h22,x01,y01,x02,y02,x12,y12]`, with upper entries x + i√3 y. The proof verifies continuously variable complex measurement directions by testing an entire two-dimensional complex subspace at once.

The [purity certificate](certificates/purity-separators.json) has SHA-256 `f8dc30f5d285470dc197a399471a7550636df4fa4104e39f815471fd0eca2503`. The [common-state certificate](certificates/common-state.json) has SHA-256 `2259870592298324e3b5bdd0beab1a26836d511c5abe4c5c8133e0ff17cc1d4c`. The replay also verifies every listed file against SHA256SUMS. Saved reference results are in [evidence](evidence/).

Published controls and papers are linked in [the proof](PROOF.md). This is a local research result for the fixed Alice measurements. The general Physics Commons problem allows other choices for Alice.
