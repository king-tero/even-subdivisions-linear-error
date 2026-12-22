# A linear error term for asymmetric extremal numbers of even subdivisions

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25543574.svg)](https://doi.org/10.5281/zenodo.25543574)

**Bernardo Quintero** · [ORCID: 0009-0001-4667-150X](https://orcid.org/0009-0001-4667-150X) · **DOI:** [`10.5281/zenodo.25543574`](https://doi.org/10.5281/zenodo.25543574) · **certXiv:** [certxiv:2612.00174](https://certxiv.org/abs/certxiv:2612.00174)

[Article](even.pdf) · [LaTeX source](even.tex)

Let $m\le n$ be positive integers. Every forbidden pattern has at least one edge. How many edges can a bipartite graph with part sizes $m,n$ have if it has no copy of a given subdivision? We allow a copy in either orientation. In $F^{(L)}$ every edge of $F$ is replaced by an internally disjoint path of length $L$.

For fixed even $L\ge 2$ and every fixed loopless multigraph $F$, the paper proves

$$
\operatorname{ex}(m,n,F^{(L)})=O_{F,L}(m^{1/2+1/L}\sqrt{n}+n).
$$

For the complete bipartite graph with $2\le s\le t$, the sharper bound is

$$
\operatorname{ex}(m,n,K_{s,t}^{(L)})=O_{s,t,L}(m^{1/2+(1-1/s)/L}\sqrt{n}+n).
$$

[Jiang and Longbrake, Theorems 1.6 and 1.7](https://arxiv.org/pdf/2507.03261v2#page=4) obtained these bounds with $n\log m$ in the error term. The paper answers their [question in Section 6.1, p. 28](https://arxiv.org/pdf/2507.03261v2#page=28). The new range for both bounds is $L\ge 4$.

For $L=2$ the first bound follows by counting pairs. [Ködmön, Li and Zeng](https://arxiv.org/abs/2412.10204v3) established the linear threshold for $K_{s,t}^{(2)}$ even with the branch vertices prescribed to lie on the smaller side. Jiang and Longbrake explain on p. 27 how their Proposition 6.1 and that method give the second bound for all $m\le n$.

Theorem 3 gives the sharper bound for even subdivisions of incidence graphs of $s$-uniform, $s$-partite hypergraphs with a common point, allowing repeated edges. For $L=2$ we can drop the partition assumption. The odd-length question in Section 6.2 of Jiang and Longbrake remains open.

## Proof and reproduction

The proof is mathematical. A branching random walk bounds the discarded weight of a family of subtree embeddings independently of the degree ratios.

From a fresh copy, check the files with `sha256sum --strict -c SHA256SUMS`. To rebuild the paper, run `pdflatex -no-shell-escape -halt-on-error even.tex` twice. The source includes its own bibliography.

AI assisted with the research, proofs, exposition and verification. This repository is distributed under the [Apache License 2.0](LICENSE).
