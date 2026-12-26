# Structured coordinate systems in Lᵖ(ℝ)

Lean formalization of the main results of *Structured coordinate systems in Lᵖ(ℝ)* by Daniel Freeman, Lukas Liehr, Thomas Schlumprecht, Thomas Speckhofer and Mitchell A. Taylor.

[**Read the results**](Results/results.pdf) · [LaTeX source](Results/results.tex) · [**Lean statements**](Challenge.lean) · [**Lean proofs**](Solution.lean)

## Mathematical context

Can translates of one function be ordered to form a Schauder basis of $L^p(\mathbb R)$? This is the basis question in [Odell, Sari, Schlumprecht and Zheng, Problem 4.4](https://arxiv.org/pdf/0906.1162#page=27) and [Freeman, Odell, Schlumprecht and Zsák, Problem 6.1(i)](https://arxiv.org/pdf/1209.4619#page=20). A Schauder basis gives a unique norm-convergent expansion of every function. Theorem 1.3 gives an affirmative answer throughout $1<p<\infty$. Theorem 1.5 determines exactly which sets of exponents can share a generator.

## Sources and scope

The eight theorems and two corollaries below follow the **five-author revision in preparation**. The self-contained [statement sheet](Results/results.pdf) and its [TeX source](Results/results.tex) give the definitions, hypotheses and numbering used here. The blue names in the PDF link to the same statements on the main branch.

The [earlier paper on arXiv](https://arxiv.org/abs/2610.18709v2) (2610.18709v2) is by Daniel Freeman, Lukas Liehr and Mitchell A. Taylor. Its Theorem 1.3 treats $2\le p<\infty$. [Version 1 of the Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-11-23-000021&version=1) compared four Lean declarations from that paper. The present formalization builds on those constructions and uses the revised statements and numbering.

## Formalized results

Each number links to the statement in `Challenge.lean`. Each declaration name links to the corresponding proof in `Solution.lean`. Both use the namespace `SchauderLp`.

| Statement | Result | Lean proof |
| --- | --- | --- |
| [Theorem 1.1](Challenge.lean#L67) | For $1\le p<\infty$, non-negative asymptotically monotone bases can have basis constant arbitrarily close to one. No non-negative basis is monotone. | [`nonneg_basis`](Solution.lean#L60) |
| [Corollary 1.2](Challenge.lean#L86) | The same conclusions hold for bases with positive biorthogonal functionals, including at $p=1$. | [`positive_biorthogonal_basis`](Solution.lean#L79) |
| [Theorem 1.3](Challenge.lean#L112) | For every $1<p<\infty$, one strictly positive entire generator and one sequence with growing gaps work over both fields. | [`translate_basis`](Solution.lean#L105) |
| [Theorem 1.4](Challenge.lean#L128) | For $1<p<\infty$, the shifts can be chosen from every unbounded subset of the line if and only if $p>2$. | [`prescribed_shifts`](Solution.lean#L121) |
| [Theorem 1.5](Challenge.lean#L159) | For nonempty $P\subseteq(1,\infty)$, a common generator exists for the complex spaces if and only if $\inf P>1$. Both $(s,\infty)$ and $[s,\infty)$ are realized exactly for every $s>1$, with rational shifts and growing gaps. | [`common_generator`](Solution.lean#L152) |
| [Theorem 1.6](Challenge.lean#L182) | For $1<p<\infty$ with $p\ne2$, a quasi-greedy basis of translates exists if and only if $p>2$. | [`quasi_greedy_iff`](Solution.lean#L177) |
| [Theorem 1.7](Challenge.lean#L191) | For $1<p<\infty$, asymptotically monotone bases of translates exist exactly at $p=2$. At $p=2$, one even entire function, strictly positive on the line, gives bases with basis constant below $1+\varepsilon$ for every $\varepsilon>0$, with rational shifts and growing gaps. | [`asymptotically_monotone_iff`](Solution.lean#L194) |
| [Theorem 1.8](Challenge.lean#L209) | For every basis of translates in $L^2$, the limsup of $(\log(n+1))^2(\lVert P_n\rVert-1)$ is infinite, and the sum of every positive power of the excess diverges. | [`projection_rate`](Solution.lean#L212) |
| [Theorem 1.9](Challenge.lean#L222) | For $1<p<\infty$ with conjugate $q$, the translates are pointwise $p$-summable almost everywhere and their coefficient functions fail pointwise $q$-summability almost everywhere. For a non-negative generator the positive and negative parts each give divergence. For arbitrary generators the coefficient functions cannot be translates of one function. | [`translate_coefficients`](Solution.lean#L225) |
| [Corollary 1.10](Challenge.lean#L273) | For $1<p<\infty$, generating a basis with growing gaps is comeagre in real $L^p$ and its non-negative cone. For a fixed countably infinite set of shifts, admitting a basic enumeration is meagre. At $p=2$ the stronger property with rational shifts, asymptotic monotonicity and arbitrarily small excess in the basis constant is comeagre. | [`generic_generators`](Solution.lean#L276) |

## Reading the Lean files

Start with [Challenge.lean](Challenge.lean). It imports only Mathlib and explains the notation as it appears. The basis vectors start at index zero, so `b.proj N` sums the first $N$ terms. Real and complex bases in Theorems 1.3 and 1.7 share the same generator and the same shifts. Theorem 1.6 leaves the Hilbert case open.

In Theorem 1.5 the generator may differ between the two rays. Within either ray its integrability exponents and its basis exponents coincide, and the shifts may vary with the exponent. The generator tends to zero at both ends of the line.

In Theorem 1.9 the coefficient pairing is bilinear, including over the complex field. For a non-negative generator the coefficient functions are real almost everywhere by [`Represents.real_of_positive`](Lean_Code/Update/Dual.lean#L76). In Corollary 1.10 the cone carries the relative norm topology.

The proofs use Mathlib's `SchauderBasis`. The equivalence with unique norm-convergent expansions is proved in [UniqueExpansion](Lean_Code/Basis/UniqueExpansion.lean). [Routes](Lean_Code/Update/Routes.lean) connects the proofs to the ten statements.

| Part of the proof | Entry points |
| --- | --- |
| Positive bases and functionals | [Paired construction](Lean_Code/Update/Paired.lean), [endpoint](Lean_Code/Update/Endpoint.lean) |
| Generators and shifts | [Lattice](Lean_Code/Update/Lattice.lean), [realization on the line](Lean_Code/Update/Physical.lean), [entire functions](Lean_Code/Update/Entire.lean), [selection](Lean_Code/Update/BaireRay.lean) |
| Prescribed sets and greedy bases | [Integer obstruction](Lean_Code/Update/Integer.lean), [quasi-greedy results](Lean_Code/Update/ArchiveBridge.lean) |
| Asymptotic monotonicity | [Rank obstruction](Lean_Code/Update/RankProof.lean), [Hilbert model](Lean_Code/Update/SharpModel.lean), [assembly](Lean_Code/Update/HilbertAssembly.lean) |
| Projection norms and coefficient functions | [Rate](Lean_Code/Update/Rate.lean), [local divergence](Lean_Code/Update/LocalProof.lean), [duality](Lean_Code/Update/Dual.lean) |
| Generic generators | [Fixed sets](Lean_Code/Update/Fixed.lean), [category](Lean_Code/Update/Category.lean) |

## Build

The toolchain is [Lean v4.35.0](lean-toolchain). Mathlib is pinned in [lake-manifest.json](lake-manifest.json).

```bash
lake exe cache get
lake build
```

The ten `sorry` warnings in [Challenge.lean](Challenge.lean) mark the intentionally omitted proofs. [Solution.lean](Solution.lean) supplies all ten proofs. They use only `propext`, `Quot.sound` and `Classical.choice`. [comparator.json](comparator.json) lists the declarations in manuscript order.

## Palomar

This branch uses Lean's module system. [formalization.yaml](formalization.yaml) records the source, methods and review status. The [preflight workflow](.github/workflows/palomar-preflight.yml) runs mechanical verification on each push to `palomar`. Registration is a separate step. The [main branch](https://github.com/lukasliehr/Structured-Coordinate-Systems/tree/main) contains the same public statements under the Showcase filenames.

The code is released under the [Apache License 2.0](LICENSE).
