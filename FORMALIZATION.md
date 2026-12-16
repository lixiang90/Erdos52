# Formal proof map

The main file is [Erdos52.lean](Erdos52.lean). Names below are relative to `Erdos52` unless qualified otherwise. The checked result is conditional. Two project inputs remain beyond Theorem A.

```text
Theorem A + ResolutionInput
    → Geometry.HypothesisG
    → Recovery.finite_recovery
    → Recovery.uniform_recovery
    → Recovery.labeled_recovery

LargeExamples x → Information.Sources (1/x)

LabeledRecovery + Sources + PathInput
    → PathEstimates
    → FamilyAt (1/x)
    → 29/4 < 1/x
    → exclusion for x > 4/29
    → Bound
```

The last arrows use the range conditions in [the main file](Erdos52.lean). The exponent is $2-4/29=54/29$. The coefficient in `Bound` is uniform over all nonempty finite integer sets at each fixed positive exponent loss.

## What is assumed

1. [Theorem A](Erdos52/Upstream/Vojta.lean) is the proposition `OAI.NumberTheory.Vojta.TruncatedHeightInequality`. The definitions are adapted from [OpenAI's statement](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Statements.lean#L292-L304) through the end of the arithmetic section, under the accompanying [Apache 2.0 license](Erdos52/Upstream/LICENSE.openai). This project ports the statement to Lean 4.36.0. It does not build [the upstream proof](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Main.lean#L43-L65).
2. [ResolutionInput](Erdos52/Geometry/Resolution.lean) asks for a fixed prefix length for each prime ideal tower. For every positive tail length it requires a smooth proper integral model over the rationals, a normal crossings boundary, a big line bundle, Weil heights, and rational lifts over a principal open avoiding the chosen exceptional set. The height comparison is for $2M(K+D)-H+H_B$ with $M=(b-1)^2$. Outside a fixed finite set each boundary hit must force a coordinate of the tuple to vanish modulo its prime. The construction of these data, from dimension stabilization and relative differentiation through resolution and spreading out, is open.
3. [PathInput](Erdos52/Reduction/Paths.lean) requires a mathematical construction from normalized experiments using labeled recovery. Its output specifies limiting scalars, the base inequalities and branch-dependent estimates. The unresolved work includes the long-observation and switching arguments, simultaneous selection of cells, transfer and endpoint inequalities, and the single-term comparisons for A and B in Sections 3–9. In particular the approximate single-term hypotheses still encode a large part of the proposed reduction. They need a proof from the experiments.

These are arguments of `sum_product_of_theorem_A`. A dependency report containing only the standard Lean axioms is compatible with all three arguments being present.

## Geometry checked in Lean

- [Points](Erdos52/Geometry/Points.lean) uses primitive integer vectors with negative first coordinate and zero coordinate sum. Dropping the final coordinate identifies the sum hyperplane with a vector space of dimension $b$. The common prime condition is imposed for every point, equivalently at the minimum height in a nonempty finite family. Failure of G produces arbitrarily high rows with unbounded length.
- [Positions](Erdos52/Geometry/Positions.lean), [Selection](Erdos52/Geometry/Selection.lean), [Locus](Erdos52/Geometry/Locus.lean) and [Tower](Erdos52/Geometry/Tower.lean) use an iterated ultrafilter. Increasing projections contract the vanishing ideals exactly. Noetherianity gives simultaneous realization of the ideal and avoidance of a nonvanishing polynomial in arbitrarily high rows. Any principal open of the prefix admits arbitrarily many continuations in general position above a common point.
- [Counting](Erdos52/Geometry/Counting.lean) proves that the degree-one discriminant contribution vanishes and that the norm index is injective on the finite primes. It bounds the original truncated finsum under the local hit condition.
- [Tuples](Erdos52/Geometry/Tuples.lean) applies A with degree bound one and $\epsilon=1/(2M)$. [Amplify](Erdos52/Geometry/Amplify.lean) chooses the tail length before choosing the height cutoff. [Resolution](Erdos52/Geometry/Resolution.lean) assembles the deduction of G.
- [Wronskian](Erdos52/Geometry/Wronskian.lean) proves the existence of independent derivative rows of orders at most $0,\ldots,b-1$ from independence over the common constants. [Poles](Erdos52/Geometry/Poles.lean) derives determinant and product valuation bounds given local derivative control and a bound on the top form. These are standalone lemmas for the outstanding construction. They do not assert that such a resolution or its differential lattices exist.

## Entropy recovery checked in Lean

[Recovery](Erdos52/Entropy/Recovery.lean) proves a finite estimate for any independent laws on finite spaces. The rational coordinates of $F$ sum to one and every nonempty subsum is nonzero. All coordinates of $G$ are nonzero. For fixed arity and $0<\theta<1$, a uniform $C$ satisfies

$$
\theta(H(F)+H(G)) \le H(FG)+C.
$$

- [Objective](Erdos52/Entropy/Objective.lean) derives the integer query inequality from maximality under independent restrictions. [Misses](Erdos52/Entropy/Misses.lean) and [Spread](Erdos52/Entropy/Spread.lean) give a uniform bound on the largest atom of a nonconstant query.
- [Primitive](Erdos52/Geometry/Primitive.lean), [Cover](Erdos52/Geometry/Cover.lean) and [Relations](Erdos52/Entropy/Relations.lean) turn valuation differences and G into an additional relation of positive mass.
- [Span](Erdos52/Entropy/Span.lean) counts coordinate subsets failing to span the constant function one. [Descent](Erdos52/Entropy/Descent.lean) strictly decreases this count on a positive-mass restriction. [Charge](Erdos52/Entropy/Charge.lean) bounds the cost. Strong induction on the total sample-space size avoids any assumption that a chosen maximizer exists.
- [Uniform](Erdos52/Entropy/Uniform.lean) converts the finite inequality to a uniform error $\epsilon\ell$ under an entropy budget $D\ell$. [Working](Erdos52/Entropy/Working.lean) proves the labeled estimate with fresh independent coordinates. It uses strictly positive sample weights, normalized coefficients specified by the label, and a finite cover $S$ of the input image. The additional error at exceptional mass $\delta$ is $\delta\log |S|$.

## From the experiments to the certificates

[Source](Erdos52/Entropy/Source.lean) derives the normalized input bounds at arbitrarily large scales. The two-fold image bound in units of $\ell=x\log n$ is $2N-1$ for $N=1/x$. The first entropy increment is at most $N-1$ for uniform draws. A density bound $C/n$ adds $\log C$ in unnormalized units.

[Recurrences](Erdos52/Reduction/Recurrences.lean) and [Branches](Erdos52/Reduction/Branches.lean) convert the five-step and two-term inequalities into certificate rows. [Limits](Erdos52/Reduction/Limits.lean) extracts a common coordinatewise limit of bounded estimates with errors tending to zero. A finite disjunction passes to the limit even when the selected alternative varies. The two generated profiles have [249](Erdos52/Reduction/HighProfile.lean) and [394](Erdos52/Reduction/InteriorProfile.lean) remaining single-term constraints. The tolerance applies to the integer-scaled rows. All row scales are fixed positive constants.

The case split, compactness and arithmetic are downstream of `PathInput`. The separate [shared-noise identity](Erdos52/Information.lean) and [mixed-layer sums](Erdos52/Mixed.lean) do not yet derive the path estimates. [Audit.lean](Audit.lean) prints the open inputs, the assembled theorem signature and axiom reports. Reproduction commands are in the [README](README.md#reproduce-the-checks).
