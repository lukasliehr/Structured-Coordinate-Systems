# Structured coordinate systems in Lᵖ(ℝ)

Lean formalization of the main results of *Structured coordinate systems in Lᵖ(ℝ)* by Daniel Freeman, Lukas Liehr, Thomas Schlumprecht, Thomas Speckhofer and Mitchell A. Taylor.

[**Read the results**](Results/results.pdf) · [LaTeX source](Results/results.tex) · [**Lean statements**](Challenge.lean) · [**Lean proofs**](Solution.lean)

For each $1<p<\infty$, there is a strictly positive entire function whose translates form a Schauder basis of $L^p(\mathbb{R})$. Theorem 1.5 determines when one generator can serve several exponents. The other results describe positivity, the choice of shifts, partial sum projections, coefficient functions and genericity.

## Formalized results

The numbers follow the five-author revision of the [earlier paper](https://arxiv.org/abs/2610.18709). Each number links to its statement. Each name links to its proof in namespace `SchauderLp`.

| Statement | Result | Lean proof |
| --- | --- | --- |
| [Theorem 1.1](Challenge.lean#L67) | Non-negative asymptotically monotone bases have constants arbitrarily close to one. No non-negative basis is monotone. | [`nonneg_basis`](Solution.lean#L60) |
| [Corollary 1.2](Challenge.lean#L86) | The same conclusions hold for bases with positive biorthogonal functionals, including at $p=1$. | [`positive_biorthogonal_basis`](Solution.lean#L79) |
| [Theorem 1.3](Challenge.lean#L112) | For every $1<p<\infty$, one strictly positive entire generator and one sequence with growing gaps work over both fields. | [`translate_basis`](Solution.lean#L105) |
| [Theorem 1.4](Challenge.lean#L128) | Every unbounded set contains suitable translation parameters exactly when $p>2$. | [`prescribed_shifts`](Solution.lean#L121) |
| [Theorem 1.5](Challenge.lean#L159) | A common generator exists for a nonempty set $P$ of exponents exactly when $\inf P>1$. Both open and closed rays are realized exactly. | [`common_generator`](Solution.lean#L152) |
| [Theorem 1.6](Challenge.lean#L182) | For $p\ne 2$, a quasi-greedy basis of translates exists exactly when $p>2$. | [`quasi_greedy_iff`](Solution.lean#L177) |
| [Theorem 1.7](Challenge.lean#L191) | Asymptotically monotone bases of translates exist exactly at $p=2$. One even entire generator works for every tolerance. | [`asymptotically_monotone_iff`](Solution.lean#L194) |
| [Theorem 1.8](Challenge.lean#L209) | For any basis of translates in $L^2$, the logarithmically weighted projection excess has infinite limsup, and every positive power sum diverges. | [`projection_rate`](Solution.lean#L212) |
| [Theorem 1.9](Challenge.lean#L222) | The translates and their coefficient functions have opposite pointwise summability laws. The coefficient functions cannot be translates of one function. | [`translate_coefficients`](Solution.lean#L225) |
| [Corollary 1.10](Challenge.lean#L273) | The existence of a basis is generic in the real space and its non-negative cone. Prescribing a countably infinite set of shifts gives a meagre set of generators. | [`generic_generators`](Solution.lean#L276) |

## Reading the Lean files

Start with [Challenge.lean](Challenge.lean). It imports only Mathlib and explains the notation as it appears. The basis vectors start at index zero, so `b.proj N` sums the first $N$ terms. Real and complex bases in Theorems 1.3 and 1.7 share the same generator and the same shifts. Theorem 1.6 leaves the Hilbert case open.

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
