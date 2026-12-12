# A ninth projective Bob input when Alice has no cross-basis zeros

At maximal entanglement, if the four projective Alice bases have no perpendicular pair across different bases, even **nine** projective Bob inputs cannot block all words. The [eight-input theorem](PROJECTIVE.md) imposes no such restriction on Alice.

Under this hypothesis Alice's graph consists of four disjoint triangles. A Bob basis disjoint from Alice has at most one zero per Alice basis and covers at most five words. A Bob basis sharing two rays must be identical to one Alice basis, so covers no word. If a Bob basis shares just one ray $p$, a blocked word cannot select $p$, as no other Alice basis can hit it. The two alternative Alice answers at this input both hit $p$. The other three inputs must therefore hit both remaining Bob labels. If at most two of those three inputs have a zero, there are at most $2\cdot3=6$ blocked words. Otherwise the only productive distribution of the three hits is $(1,2)$ in some order, giving $2\cdot1\cdot5=10$ blocked words.

Since $81>9\cdot6$, a minimal cover with at most nine members must contain a ten-word pattern. All ten-word patterns are equivalent. Put $p$ at bit 0, put the singleton hit in the second Alice basis, and put each hit at the first slot of its basis. The three masks are then $(6,9,577)$.

[noedge.py](noedge.py) uses the common [projective enumeration](projective.cpp) with an entry point fixing this pattern and its graph. It enumerates **32** minimal covers through this pattern, all of size nine. They give one predicate after relabelling. Its single [conditional loss certificate](covers9.jsonl.gz) rules it out by exact arithmetic. This leaves the nine-input case with a cross-basis perpendicularity open.

From this directory run `python3 -B noedge.py`. Requirements are the same as for the [general eight-input check](PROJECTIVE.md).
