# A linear error term for asymmetric extremal numbers of even subdivisions

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25543574.svg)](https://doi.org/10.5281/zenodo.25543574)

**Bernardo Quintero** · [ORCID: 0009-0001-4667-150X](https://orcid.org/0009-0001-4667-150X) · **DOI:** [`10.5281/zenodo.25543574`](https://doi.org/10.5281/zenodo.25543574) · **certXiv:** [certxiv:2612.00174](https://certxiv.org/abs/certxiv:2612.00174)

[Article](even.pdf) · [LaTeX source](even.tex) · [Lean 4 proof (`lean/`)](lean/) · [Specification & axiom checks](lean/Checks.lean)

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

## Lean 4 formal verification (`v4.34.1`, `TCB-0`)

Starting in `v2`, the directory [`lean/`](lean/) contains a complete, 100% self-contained **Lean 4.34.1 / Mathlib `v4.34.1`** formalization (**10,662 lines** across 6 files; zero external unformalized theorems; `autoImplicit = false`, `warningAsError = true`; targeted Mathlib imports only, zero `MeasureTheory`; zero `sorry`, `admit`, custom axioms, `native_decide`, `unsafe`, `partial`, `opaque`, or `set_option`). All three theorems and all four lemmas in `even.tex` are proved unconditionally using only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`, including inline proofs of minimum-degree pruning, Turán's theorem, and the finite hypergraph Ramsey theorem.

| File | Lines | Contents |
|---|---:|---|
| [`lean/EvenSubdiv/Defs.lean`](lean/EvenSubdiv/Defs.lean) | 276 | Core definitions (`IsBipAdj`, `exBipartite`, `Multigraph`, `subdivision`, `completeBipartite`, `Hypergraph`, `HasApex`, `IsPartite`, `incidenceMultigraph`, `Host`, `BipTree`, `treeWeight`, `famWeight`, `treeNorm`, `IsHeavy`, `IsLight`, `IsAdmissible`, `IsRobust`, `IsSimplePath`, `IsLinked`), placed first alphabetically inside `EvenSubdiv/` for direct inspection |
| [`lean/EvenSubdiv/Walks.lean`](lean/EvenSubdiv/Walks.lean) | 3,467 | §2.1–§2.3: `prune_bipartite`, branching random walk weight identity (`sum_treeWeight_eq_treeNorm`), subtree projections, injectivity bound, split multiplicativity, `turan_edges_nat`, `hypergraph_ramsey`, **Lemma 4** (`lem_robust`), leaf-moving (`IsRobust.move_leaf`), `pathTree`, and `spiderTree` |
| [`lean/EvenSubdiv/Paths.lean`](lean/EvenSubdiv/Paths.lean) | 2,636 | §3–§4: **Lemma 5** (`lem_stretch`), recursive retained/bad path families, `exists_subdivision_copy_of_linked`, and **Theorem 1** (`theorem_multi`, proved uniformly for all even $L = 2k \ge 2$) |
| [`lean/EvenSubdiv/Spiders.lean`](lean/EvenSubdiv/Spiders.lean) | 4,016 | §5–§6: **Lemma 6** (`lem_diffuse`), spider deletion process, **Lemma 7** (`lem_targets`), **Theorem 3** (`theorem_inc`, both $s$-partite and general $L = 2$ cases), and **Theorem 2** (`theorem_simple`) |
| [`lean/EvenSubdiv.lean`](lean/EvenSubdiv.lean) | 4 | Root import module |
| [`lean/Checks.lean`](lean/Checks.lean) | 263 | In `defaultTargets`: 18 `rfl` definitional unfolding checks, 12 exact `@` top-level signature guards (Theorems 1–3, Lemmas 4–7, plus 5 core helpers), and 12 `#guard_msgs in #print axioms` guards |

### Paper-to-Lean mapping

| Paper statement | Lean declaration |
|---|---|
| Theorem 1 (`\label{thm:multi}`) | `EvenSubdiv.theorem_multi` |
| Theorem 2 (`\label{thm:simple}`) | `EvenSubdiv.theorem_simple` |
| Theorem 3 (`\label{thm:inc}`) | `EvenSubdiv.theorem_inc` |
| Lemma 4 (`\label{lem:robust}`) | `EvenSubdiv.lem_robust` |
| Lemma 5 (`\label{lem:stretch}`) | `EvenSubdiv.lem_stretch` |
| Lemma 6 (`\label{lem:diffuse}`) | `EvenSubdiv.lem_diffuse` |
| Lemma 7 (`\label{lem:targets}`) | `EvenSubdiv.lem_targets` |

### Reproducing the checks

From a fresh copy, verify file checksums and rebuild the Lean 4 proof (pinned to `leanprover/lean4:v4.34.1`, Mathlib rev `d13f23b723b8a846827a245b89c10fc7d3f11612`):

```bash
sha256sum --strict -c SHA256SUMS
cd lean
lake exe cache get
lake build
lake env leanchecker --fresh Checks
```

On the author's Lean 4.34.1 build host (with cached Mathlib), `lake build` compiles all 6 modules in ~41 s (0 errors, 0 warnings; `Defs` 0.98 s, `Walks` 13 s, `Paths` 9.6 s, `Spiders` 15 s, `EvenSubdiv` + `Checks` 2.8 s) and `lake env leanchecker --fresh Checks` passes with exit code `0` (replaying the full transitive closure of `Checks`, which imports `EvenSubdiv` and all four submodules).

To rebuild the paper PDF from the unchanged `v1` source, run `pdflatex -no-shell-escape -halt-on-error even.tex` twice. The source includes its own bibliography.

### `v2` release notes

- `even.tex` and `even.pdf` retain the unchanged `v1` manuscript; `v2` adds the complete Lean 4.34.1 (`TCB-0`) formalization in `lean/`, `certxiv.json`, GitHub Actions workflow `.github/workflows/verify.yml`, and structured claim mappings, aligning the repository with the `TCB-0` declaration and pinning the release commit.
- Three compressed one-line points noted in the `v1` prose (all checked explicitly in `lean/`): (i) a "stationary $j$-edge walk" (Subsection 2.1, Eq. (4), §4, Lemma 6) means the side-conditioned branching random walk on a $j$-edge path; (ii) in Subsections 3.1 and 6.1, 1-edge paths automatically have only light endpoint classes because in a simple host graph each ordered vertex pair supports at most one 1-edge copy of weight $1 < \eta = H_1$; (iii) because every member of a robust family is injective, its interior is automatically disjoint from its leaf images even when a fixed leaf image lies in the external forbidden set (Lemma 5 zero-length case and Lemma 7), and after pruning in §2 the surviving vertex parts satisfy $|M'| \le m$ and $|N'| \le n$ with $a, b$ fixed from $G_0$.

AI assisted with the research, proofs, Lean 4 formalization, exposition and verification. This repository is distributed under the [Apache License 2.0](LICENSE).
