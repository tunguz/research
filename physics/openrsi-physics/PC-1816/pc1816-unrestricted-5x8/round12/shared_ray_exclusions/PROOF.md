# Eleven additional exclusions in the shared-ray census

At maximal entanglement, 11 more Alice basis types in the round-eleven census admit a deterministic classical response for any finite collection of Bob POVMs. The incidence test applies in every complex qutrit realization of each type. It covers 999,890 projective Bob skeletons at \(5\times8\) and 1,803,252 at \(6\times7\).

## A word that every Bob measurement must allow

Use the complex conjugates of Alice's basis rays in Bob's coordinates. With shared state \(\Phi_3\), a PSD Bob effect \(E\) paired with a unit Alice ray \(u\) in these coordinates has probability \(\langle u,Eu\rangle/3\). This vanishes exactly when \(Eu=0\). A word selects one ray per Alice basis. A Bob setting excludes the word if every effect annihilates at least one of its selected rays. If a word survives every setting, pick one surviving outcome per setting. Those choices give a deterministic classical response on the quantum support.

**Plane criterion.** Suppose a two-dimensional complex subspace \(W\) and a traceless Hermitian \(H\) on \(W\) admit a word with every selected unit ray \(u\) in \(W\) and \(\langle u,Hu\rangle>0\). This word survives every Bob setting.

To see this, compress all effects \(E_b\) of one setting to \(W\). If it excluded the word, each compression \(F_b=P_W E_b|_W\) would annihilate a selected ray \(u_b\). A nonzero such compression is a positive multiple of the projector onto the unique line \(W\cap u_b^\perp\). On a unit vector of this line the expectation of \(H\) is \(-\langle u_b,Hu_b\rangle<0\). At least one compression is nonzero, since \(\sum_b F_b=I_W\). The sum of their pairings with \(H\) would therefore be strictly negative, whereas \(\operatorname{Tr}(H I_W)=0\).

## Incidence conditions that supply the word

1. **Two-ray transversal.** Two distinct rays \(r,s\) meet every basis. If they are nonorthogonal, set \(W=\operatorname{span}(r,s)\) and \(H=P_r+P_s-I_W\). Its expectation on each of the two unit rays is \(|\langle r,s\rangle|^2>0\). Select either available ray in each basis.

   If \(r\perp s\), set \(W=s^\perp\) and choose traceless \(H\) with positive expectation on \(r\). Subject to this strict inequality, choose \(H\) avoiding zero expectation on the other two rays of every basis containing \(s\). Each equality to avoid is a proper real hyperplane in the traceless Hermitians on \(W\). For each such basis the two rays form an orthonormal basis of \(W\), so exactly one has positive expectation. In every basis missing \(s\), choose \(r\).

2. **A common perpendicular plane.** There are three distinct rays \(s,r,t\). Two different bases through \(s\) contain \(r\) and \(t\) respectively, and every basis missing \(s\) contains \(r\) or \(t\). Both alternatives lie in \(W=s^\perp\). In the basis \(\{s,r,u\}\), the third ray \(u\) is the unique line in \(W\) orthogonal to \(r\). Distinct bases through \(s\) share only \(s\), hence \(t\ne u\) and \(\langle r,t\rangle\ne0\). Start with \(H=P_r+P_t-I_W\). Its expectations on \(r,t\) are strictly positive. A sufficiently small traceless perturbation preserves these inequalities and avoids the finitely many zero-expectation hyperplanes from bases through \(s\). Select a positive ray in every basis as above.

The six previous round-eleven exclusions have a ray incident to at least \(m-1\) bases. Such a ray and any ray from the remaining basis form a two-ray transversal. When the shared ray occurs everywhere, use any other ray for the second member.

## Exact census application

| Shape | Previous IDs | Additional two-ray IDs | Additional common-plane IDs | Additional skeletons | Remaining shared types |
|---|---|---|---|---:|---:|
| \(5\times8\) | 10, 16, 18 | 9, 14, 17 | 15 | 999,890 | 12 |
| \(6\times7\) | 26, 44, 46 | 23, 25, 38, 40, 45 | 42, 43 | 1,803,252 | 39 |

The remaining count is relative to these two rounds' structural rules. The skeleton counts are the round-eleven multiplicities of disjoint Alice-type rows. The argument applies to projective measurements on Alice's side at maximal entanglement. It places no restriction on Bob's effect ranks or the number of outcomes.

## Standalone replay

Run this command from the directory containing this proof. It uses only the Python standard library.

```sh
python3 -B verify_shared_ray_exclusions.py
```

The verifier reconstructs every Alice basis from the frozen incidence lists, checks it against the listed ray triples, separates the prior degree exclusions, and searches all labeled ray pairs and all pairs of bases through a shared ray. Each reported witness is checked against the geometric premises. The JSON output gives each witness and its skeleton count. Built-in controls test an orthogonal alternative, an uncertified plane incidence, incomplete coverage, and relabeling.

The bundled [census](aa_sharing_census_r11.json) is a byte-identical copy of the [round-eleven input](../../round11/proj13_pilot/results/aa_sharing_census_r11.json). Both have SHA-256 `8051cc348df6e89f252e7b01b65d109d3b0f0bb374d541547c4a26955bbff095`. The optional `--census PATH` argument allows a direct replay against the earlier input. Round eleven supplies the canonical enumeration and its Burnside counts. This verifier recomputes the obstruction on each incidence row and totals the certified row multiplicities. [Round-eleven census proof](../../round11/proj13_pilot/REPORT.md)
