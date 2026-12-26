# Structured coordinate systems in Lᵖ(ℝ)

Lean formalization of the main results of *Structured coordinate systems in Lᵖ(ℝ)* by Daniel Freeman, Lukas Liehr, Thomas Schlumprecht, Thomas Speckhofer and Mitchell A. Taylor.

[**Read the results**](Results/results.pdf) · [LaTeX source](Results/results.tex) · [**Lean statements**](Showcase.lean) · [**Lean proofs**](Showcase_WithProofs.lean)

For each $1<p<\infty$, there is a strictly positive entire function whose translates form a Schauder basis of $L^p(\mathbb{R})$. Theorem 1.5 determines when one generator can serve several exponents. The other results describe positivity, the choice of shifts, partial sum projections, coefficient functions and genericity.

## Formalized results

The numbers follow the five-author revision of the [earlier paper](https://arxiv.org/abs/2610.18709). Each number links to its statement. Each name links to its proof in namespace `SchauderLp`.

| Statement | Result | Lean proof |
| --- | --- | --- |
| [Theorem 1.1](Showcase.lean#L56) | Non-negative asymptotically monotone bases have constants arbitrarily close to one. No non-negative basis is monotone. | [`nonneg_basis`](Showcase_WithProofs.lean#L56) |
| [Corollary 1.2](Showcase.lean#L75) | The same conclusions hold for bases with positive biorthogonal functionals, including at $p=1$. | [`positive_biorthogonal_basis`](Showcase_WithProofs.lean#L75) |
| [Theorem 1.3](Showcase.lean#L101) | For every $1<p<\infty$, one strictly positive entire generator and one sequence with growing gaps work over both fields. | [`translate_basis`](Showcase_WithProofs.lean#L101) |
| [Theorem 1.4](Showcase.lean#L117) | Every unbounded set contains suitable translation parameters exactly when $p>2$. | [`prescribed_shifts`](Showcase_WithProofs.lean#L117) |
| [Theorem 1.5](Showcase.lean#L148) | A common generator exists for a nonempty set $P$ of exponents exactly when $\inf P>1$. Both open and closed rays are realized exactly. | [`common_generator`](Showcase_WithProofs.lean#L148) |
| [Theorem 1.6](Showcase.lean#L171) | For $p\ne 2$, a quasi-greedy basis of translates exists exactly when $p>2$. | [`quasi_greedy_iff`](Showcase_WithProofs.lean#L173) |
| [Theorem 1.7](Showcase.lean#L180) | Asymptotically monotone bases of translates exist exactly at $p=2$. One even entire generator works for every tolerance. | [`asymptotically_monotone_iff`](Showcase_WithProofs.lean#L190) |
| [Theorem 1.8](Showcase.lean#L198) | For any basis of translates in $L^2$, the logarithmically weighted projection excess has infinite limsup, and every positive power sum diverges. | [`projection_rate`](Showcase_WithProofs.lean#L208) |
| [Theorem 1.9](Showcase.lean#L211) | The translates and their coefficient functions have opposite pointwise summability laws. The coefficient functions cannot be translates of one function. | [`translate_coefficients`](Showcase_WithProofs.lean#L221) |
| [Corollary 1.10](Showcase.lean#L262) | The existence of a basis is generic in the real space and its non-negative cone. Prescribing a countably infinite set of shifts gives a meagre set of generators. | [`generic_generators`](Showcase_WithProofs.lean#L272) |

## Reading the Lean files

Start with [Showcase.lean](Showcase.lean). It imports only Mathlib and explains the notation as it appears. The basis vectors start at index zero, so `b.proj N` sums the first $N$ terms. Real and complex bases in Theorems 1.3 and 1.7 share the same generator and the same shifts. Theorem 1.6 leaves the Hilbert case open.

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

The toolchain is [Lean v4.33.0](lean-toolchain). Mathlib is pinned in [lake-manifest.json](lake-manifest.json).

```bash
lake exe cache get
lake build
```

The ten `sorry` warnings in [Showcase.lean](Showcase.lean) mark the intentionally omitted proofs. [Showcase_WithProofs.lean](Showcase_WithProofs.lean) supplies all ten proofs. They use only `propext`, `Quot.sound` and `Classical.choice`. [comparator.json](comparator.json) lists the declarations in manuscript order.

The [palomar branch](https://github.com/lukasliehr/Structured-Coordinate-Systems/tree/palomar) provides the corresponding `Challenge.lean` and `Solution.lean` in the Palomar submission layout.
