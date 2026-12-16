# Formal proof map

The main file is [Erdos52.lean](Erdos52.lean). Names below are relative to `Erdos52` unless qualified otherwise. The checked result is conditional. Two project inputs remain beyond Theorem A.

```text
Failure of G → ArrayData → Prepared (growth and logarithmic Wronskian)
Prepared + ResolutionInput → OpenModel at every positive tail length
Theorem A + these models → contradiction to failure of G

Geometry.HypothesisG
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
2. [ResolutionInput](Erdos52/Geometry/Resolution.lean) asks for a fixed prefix length for each tower satisfying [Prepared](Erdos52/Geometry/Prepared.lean). Lean proves that the arrays used here yield such towers. For every positive tail length it requires a smooth proper integral model over the rationals, a normal crossings boundary, a big line bundle, Weil heights, and rational lifts over a principal open avoiding the chosen exceptional set. The height comparison is for $2M(K+D)-H+H_B$ with $M=(b-1)^2$. Outside a fixed finite set each boundary hit must force a coordinate of the tuple to vanish modulo its prime. The remaining construction includes the projective closure of the tuple locus, integral control of the differential lattices, extension of the section over the resolution, bigness, and the comparisons of heights and reductions. Upstream [exists_resolves_projective](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Geometry/Birational/Existence.lean#L76-L99) supplies a general resolution theorem. Applying it to this pair and verifying the other data are open here.
3. [PathInput](Erdos52/Reduction/Paths.lean) requires a mathematical construction from normalized experiments using labeled recovery. Its output specifies limiting scalars, the base inequalities and branch-dependent estimates. The unresolved work includes the construction and coupling of the long observations, the filtered kernel comparison, switching, simultaneous selection of cells, transfer and endpoint inequalities, and the single-term comparisons for A and B in Sections 3–9. In particular the approximate single-term hypotheses still encode a large part of the proposed reduction. They need a proof from the experiments.

These are arguments of `sum_product_of_theorem_A`. A dependency report containing only the standard Lean axioms is compatible with all three arguments being present.

## Geometry checked in Lean

- [Points](Erdos52/Geometry/Points.lean) uses primitive integer vectors with negative first coordinate and zero coordinate sum. Dropping the final coordinate identifies the sum hyperplane with a vector space of dimension $b$. The common prime condition is imposed for every point, equivalently at the minimum height in a nonempty finite family. Failure of G produces arbitrarily high rows with unbounded length.
- [Positions](Erdos52/Geometry/Positions.lean), [Selection](Erdos52/Geometry/Selection.lean), [Locus](Erdos52/Geometry/Locus.lean) and [Tower](Erdos52/Geometry/Tower.lean) use an iterated ultrafilter. Increasing projections contract the vanishing ideals exactly. Noetherianity gives simultaneous realization of the ideal and avoidance of a nonvanishing polynomial in arbitrarily high rows. Any principal open of the prefix admits arbitrarily many continuations in general position above a common point.
- [Transcendence](Erdos52/Geometry/Transcendence.lean) bounds every proper hyperplane by $b-1$ points. The first affine coordinate is transcendental over the prefix because a degree $d$ relation would cover the fiber by at most $d$ such hyperplanes on a nonempty open. [Stabilization](Erdos52/Geometry/Stabilization.lean) shows that the finite families of relatively independent coordinate subsets decrease and eventually stabilize.
- [Dimension](Erdos52/Geometry/Dimension.lean) constructs a relative transcendence basis in the coordinate rings and proves $d_{t+m}=d_t+mp$, where $d_k$ is the transcendence degree over the rationals and $p>0$ is the size of a fixed largest independent subset. [FieldBasis](Erdos52/Geometry/FieldBasis.lean) transports the basis to the fraction fields.
- [Generic](Erdos52/Geometry/Generic.lean) embeds each one-block function field into a common ultrapower of the rationals, with agreement on the prefix field. [FiniteConjugates](Erdos52/Geometry/FiniteConjugates.lean) bounds the possible images of an algebraic coefficient vector by the product of the polynomial degrees. [Independence](Erdos52/Geometry/Independence.lean) rules out any nonzero relation among the first $b$ coordinates over the relative algebraic closure.
- [Detection](Erdos52/Geometry/Detection.lean) constructs a derivation detecting any transcendental element by lifting to the dual numbers. [LogFrame](Erdos52/Geometry/LogFrame.lean) constructs the derivations dual to the logarithmic differentials of the chosen coordinates. Formal unramifiedness over the field generated by a transcendence basis gives uniqueness from values on the basis. The common constants are algebraic over the prefix.
- [Counting](Erdos52/Geometry/Counting.lean) proves that the degree-one discriminant contribution vanishes and that the norm index is injective on the finite primes. It bounds the original truncated finsum under the local hit condition.
- [Tuples](Erdos52/Geometry/Tuples.lean) applies A with degree bound one and $\epsilon=1/(2M)$. [Amplify](Erdos52/Geometry/Amplify.lean) chooses the tail length before choosing the height cutoff. [Resolution](Erdos52/Geometry/Resolution.lean) assembles the deduction of G.
- [Wronskian](Erdos52/Geometry/Wronskian.lean) proves the existence of independent derivative rows of orders at most $0,\ldots,b-1$ from independence over the common constants. The theorem `ArrayData.logarithmic_wronskian` applies this to the actual generic fiber and the specified relative derivations. [Prepared](Erdos52/Geometry/Prepared.lean) passes both growth and the logarithmic frame to the model construction. [Poles](Erdos52/Geometry/Poles.lean) separately derives determinant and product valuation estimates under local derivative and top-form bounds. Establishing those local hypotheses on the required resolution is still open.

## Entropy recovery checked in Lean

[Recovery](Erdos52/Entropy/Recovery.lean) proves a finite estimate for any independent laws on finite spaces. The rational coordinates of $F$ sum to one and every nonempty subsum is nonzero. All coordinates of $G$ are nonzero. For fixed arity and $0<\theta<1$, a uniform $C$ satisfies

$$
\theta(H(F)+H(G)) \le H(FG)+C.
$$

- [Objective](Erdos52/Entropy/Objective.lean) derives the integer query inequality from maximality under independent restrictions. [Misses](Erdos52/Entropy/Misses.lean) and [Spread](Erdos52/Entropy/Spread.lean) give a uniform bound on the largest atom of a nonconstant query.
- [Primitive](Erdos52/Geometry/Primitive.lean), [Cover](Erdos52/Geometry/Cover.lean) and [Relations](Erdos52/Entropy/Relations.lean) turn valuation differences and G into an additional relation of positive mass.
- [Span](Erdos52/Entropy/Span.lean) counts coordinate subsets failing to span the constant function one. [Descent](Erdos52/Entropy/Descent.lean) strictly decreases this count on a positive-mass restriction. [Charge](Erdos52/Entropy/Charge.lean) bounds the cost. Strong induction on the total sample-space size avoids any assumption that a chosen maximizer exists.
- [Uniform](Erdos52/Entropy/Uniform.lean) converts the finite inequality to a uniform error $\epsilon\ell$ under an entropy budget $D\ell$. [Working](Erdos52/Entropy/Working.lean) proves the labeled estimate with fresh independent coordinates. It uses strictly positive sample weights, normalized coefficients specified by the label, and a finite cover $S$ of the input image. The additional error at exceptional mass $\delta$ is $\delta\log |S|$.

## Information densities and long observations

- [Density](Erdos52/Entropy/Density.lean) proves the $1/e$ expected positive-part bound in nats when a label is added. Removing a label costs at most $2/e$ plus the conditional information in mean absolute difference. [Events](Erdos52/Entropy/Events.lean) recomputes the code in the actual restricted law. At event mass $\gamma>0$ its mean absolute change is at most $(2/e+\log 2)/\gamma$. The corresponding bound for an initially zero information density is twice this value. [Guessing](Erdos52/Entropy/Guessing.lean) gives the conditional support tail bound and a uniform estimate for any guess based on the label.
- [Absorption](Erdos52/Entropy/Absorption.lean) proves the finite absorption inequality for sums in an abelian group while keeping the joint conditional noise entropy. [Increments](Erdos52/Entropy/Increments.lean) gives subadditivity, the common-label inequality, and diminishing increments from explicit conditional factorizations.
- [Observations](Erdos52/Entropy/Observations.lean) specifies the joint finite data for each fixed length. Given these data eventually at each length and pointwise convergence of the three normalized profiles, `Information.long_observation` proves $\lim_m I_m=0$. The theorem proves monotonicity in the first limits from finite sums. It does not construct the experiments or select the subsequences from the sum-product examples. These lemmas are available for the proof of `PathInput`, which remains open.

## From the experiments to the certificates

[Source](Erdos52/Entropy/Source.lean) derives the normalized input bounds at arbitrarily large scales. The two-fold image bound in units of $\ell=x\log n$ is $2N-1$ for $N=1/x$. The first entropy increment is at most $N-1$ for uniform draws. A density bound $C/n$ adds $\log C$ in unnormalized units.

[Recurrences](Erdos52/Reduction/Recurrences.lean) and [Branches](Erdos52/Reduction/Branches.lean) convert the five-step and two-term inequalities into certificate rows. [Limits](Erdos52/Reduction/Limits.lean) extracts a common coordinatewise limit of bounded estimates with errors tending to zero. A finite disjunction passes to the limit even when the selected alternative varies. The two generated profiles have [249](Erdos52/Reduction/HighProfile.lean) and [394](Erdos52/Reduction/InteriorProfile.lean) remaining single-term constraints. The tolerance applies to the integer-scaled rows. All row scales are fixed positive constants.

The case split, compactness and arithmetic are downstream of `PathInput`. The separate [shared-noise identity](Erdos52/Information.lean) and [mixed-layer sums](Erdos52/Mixed.lean) do not yet derive the path estimates. [Audit.lean](Audit.lean) prints the open inputs, the assembled theorem signature and axiom reports. Reproduction commands are in the [README](README.md#reproduce-the-checks).
