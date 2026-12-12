# Four nearly coincident rays and the endpoints of type 6

All shared states are excluded whenever four of the five Alice bases offer a ray in one cap of projector operator radius $2/327$. This holds for any five complex qutrit bases and hence applies to all ten incidence types in this round. For types 3 and 6 it excludes a closed interval of squared overlaps $p$ between the two shared rays on disjoint pairs of settings. For type 6 we also exclude a uniform neighbourhood of the opposite endpoint $p=0$.

## A quantitative cap for any five bases

Let $z$ be a unit vector, and let $u_i$ be a chosen unit ray of basis $i$ for four distinct bases. Set $\delta=\max_i\|P_{u_i}-P_z\|_{\mathrm{op}}$. For rank-one projectors this distance is $\sqrt{1-|\langle z,u_i\rangle|^2}$. For each outcome $x$ of the remaining orthonormal basis, viability would give a decomposition $G=X_x+\sum_{i=1}^4 X_i$ of the trace-one marginal, with positive summands, $X_x x=0$ and $X_i u_i=0$. The summands can depend on $x$. Each obeys
$$
 z^*X_i z\le \|(I-P_{u_i})z\|^2\,\|X_i\|_{\rm op}\le\delta^2\operatorname{tr}X_i.
$$
Set $S=\sum_i X_i$. Then $z^*Sz\le\delta^2$, $S\preceq G$, and $Sx=Gx$. Positive Cauchy–Schwarz gives $|z^*Gx|^2\le\delta^2 x^*Gx$. Summing over $x$ gives $\|Gz\|\le\delta$.

Round 7 proves $\lambda_{\min}(G)>2/(16k^2-16k+7)$ for a viable qutrit marginal at $k$ Alice settings, here $k=5$. Viability allows one Bob measurement per word, realized on a common purification of $G$, so the bound applies whenever all 243 word decompositions exist. Necessity of the decompositions includes mixed shared states. The strict lower bound contradicts $\delta\le2/327$. [Round 7, Section 4.3](../../round7/t5_step6/REPORT.md) · [Word decomposition and purification](../../round16/planes/PROOF.md)

If two shared rays $u,v$ occur on disjoint pairs of settings, let $p=|\langle u,v\rangle|^2$. Choose their phases so $\langle u,v\rangle=\sqrt p$ and take $z=(u+v)/\sqrt{2+2\sqrt p}$. Its squared projector distance to both rays is $(1-\sqrt p)/2$. Every state is therefore excluded throughout the closed band
$$
 p\ge (1-8/106929)^2 .
$$
Among the ten types, 3, 6, 7, 13 and 19 admit such pairs directly from their listed shared rays. The cap theorem also applies to geometric clusters of four outcomes beyond those prescribed equalities. These are restrictions on configurations within types.

## The orthogonal endpoint of type 6

Let $s,u,v$ denote census rays $0,1,2$. The first two bases contain $(s,u)$ and $(s,v)$, the next two contain $u$ and $v$, respectively, and the fifth is free. Thus $u,v\in s^\perp$. At $p=0$ the three rays $s,u,v$ form an orthonormal basis and the first two bases coincide up to relabelling. The four effective settings comprise the central basis $\{s,u,v\}$, a basis through $u$, a basis through $v$, and any fifth basis. Any decompositions for all five-setting words would give decompositions for all four-setting words by choosing the same central outcome in the two copies.

These are precisely the hypotheses of Round 5 Theorem S1. In its notation take $e_0=v$, $e_1=s$, $e_2=u$. The two settings with the shared axes each have the required weight-one projector, and their remaining projectors sum to the complementary plane projector. The fourth setting is an arbitrary finite POVM. The theorem applies also when projectors or entire settings have additional coincidences. Its Born average of squared overlaps would have to be at least $28/9$ and at most $3$. Thus no marginal is viable at this endpoint. [Round 5 Theorem S1](../../round5/rigidity4/REPORT.md) · [Exact S1 calculation](../../round5/rigidity4/verify_universal_4state.py)

Allow arbitrary additional coincidences while preserving the specified labelled equalities and the five orthonormal bases. These conditions define a compact set of projector tuples. Adjoin a trace-one marginal and, for each of the 243 words, five positive summands between $0$ and $G$. The word decomposition and ray-annihilation conditions are closed. The joint feasible set is compact, so its image under $p=\operatorname{tr}(P_uP_v)$ is compact. This image omits zero by S1. Consequently there exists $\eta>0$ such that **all states** are excluded for every realization with $0\le p\le\eta$. This argument supplies no numerical value for $\eta$. At $p=0$ in type 3 the four bases through the two shared rays need not include the central basis, so the type 6 reduction has an extra hypothesis.

## Replay

Run the following command in this directory.

    python3 -B verify.py

It pins the census and the two prior verifiers, reruns their S1 and T5 calculations, checks the cap constants and bisector identity, and reconstructs the matching pairs and the type 6 endpoint incidences. [Verifier](verify.py)
