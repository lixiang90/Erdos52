# Erdos52

[Paper (PDF)](paper/erdos52.pdf) · [LaTeX source](paper/erdos52.tex) · [Lean statements](Erdos52.lean) · [Certificates](certificates/) · [中文说明](README.zh-CN.md)

## A conditional 54/29 sum–product bound for finite sets of integers

This research draft addresses [Erdős problem 52](https://www.erdosproblems.com/52). It proposes the following estimate under **Hypothesis G**, a bound on rational points in linear general position with a common set of prime divisors. For every $\varepsilon>0$ there is a $c_\varepsilon>0$ such that every nonempty finite $A\subset\mathbb Z$ satisfies

$$
\max\lbrace |A+A|,\ |AA|\rbrace \ \ge\ c_\varepsilon |A|^{54/29-\varepsilon}.
$$

Here $54/29=1.8620689655\ldots$ and the gap to the conjectured exponent $2$ is $4/29$.

**Review status.** The paper gives a proposed deduction of G from the rational-point case of the truncated Vojta inequality in [Theorem A of the cited OpenAI preprint](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L252-L296). The preprint's statement is treated as an external hypothesis. Both the geometry and the entropy reduction require independent review. The project was developed with OpenAI Codex. It is independent of the authors of the cited preprint.

## What the proofs establish

Given positive sets of size $n$ with both images of size at most $n^{2-x}$, put $N=1/x$. The paper constructs constraints using repeated sampling at both endpoints of a product. The last comparison permits different numbers of earlier records on different branches. It leads to the weights $m,m-1,\ldots,2,2$ in Section 8.5.

| Result | Scope | Source |
|---|---|---|
| `Information.shared_noise` | Finite pointwise information identity with an explicit dependence term | [Information.lean](Erdos52/Information.lean) |
| `raw_prefix` and `mixed_layers` | Telescoping and weighted summation in Sections 8.3 and 8.5 | [Mixed.lean](Erdos52/Mixed.lean) |
| `no_obstruction` | The four explicit systems at $N=29/4$ are inconsistent | [Linear.lean](Erdos52/Linear.lean) and the generated proofs below |
| `threshold` | A model of any of the four parametric systems implies $N>29/4$ | [Parameter.lean](Erdos52/Parameter.lean) and [Erdos52.lean](Erdos52.lean) |
| `from_no_examples` | From exclusion of arbitrarily large positive examples to the bound for all nonempty integer sets, with a uniform constant | [Integer.lean](Erdos52/Integer.lean) |
| `sum_product` | **Conditional on `EntropyReduction`** | [Erdos52.lean](Erdos52.lean) |

All names above are in the `Erdos52` namespace. The final theorem has type `EntropyReduction → Bound`. The premise says that for $2/15<x<1$, arbitrarily large positive examples yield a solution of one of the parametric systems at $1/x$. Its proposed proof, including translation of the entropy arguments into the formal input rows, is on paper. **A successful build alone does not prove the sum–product bound from G.**

## Reproduce the checks

Run from the repository root. The three Python checks use only the standard library of Python 3.10 or newer.

```sh
python -B -S certificates/check_mixed_layers.py
python -B -S certificates/test_checker.py
python -B -S scripts/export_lean.py --check
```

The first command reconstructs all inequalities over the rationals and checks integer cancellation at every leaf. The second tests the prefix coefficients and rejects corrupted proofs. The last compares the generated Lean files and row lists with the committed copies.

Install Lean through [elan](https://github.com/leanprover/elan). The toolchain and mathlib are pinned to v4.36.0. The initial build needs network access for dependencies. To limit the mathlib cache download to the imports used here, run

```sh
lake exe cache get Mathlib.Algebra.Order.Field.Rat Mathlib.Algebra.Order.Ring.Cast Mathlib.Tactic.Ring Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Data.Finset.Prod Mathlib.Data.Finset.Card Mathlib.Data.Finset.Union Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity
lake build
lake env lean Audit.lean
```

The largest proof, `Interior.lean`, can take several minutes to check. The Lean build consumes only the committed Lean sources and dependencies. [Audit.lean](Audit.lean) prints the definitions of the target and the open premise, then reports the axioms of the main results. The expected list contains only `propext`, `Classical.choice` and `Quot.sound`. There are no project axioms, proof placeholders or native decision procedures.

## Inspect the four certificates

| System | Parametric input | Fixed rows | Lean proof | Splits | Leaves | Weights |
|---|---|---|---|---:|---:|---:|
| High | [rows](certificates/High-param.txt) | [rows](certificates/High.txt) | [proof](Erdos52/High.lean) | 517 | 781 | 10,989 |
| CutQ | [rows](certificates/CutQ-param.txt) | [rows](certificates/CutQ.txt) | [proof](Erdos52/CutQ.lean) | 1 | 7 | 32 |
| CutS | [rows](certificates/CutS-param.txt) | [rows](certificates/CutS.txt) | [proof](Erdos52/CutS.lean) | 1 | 7 | 32 |
| Interior | [rows](certificates/Interior-param.txt) | [rows](certificates/Interior.txt) | [proof](Erdos52/Interior.lean) | 3,247 | 4,913 | 93,029 |
| Total | | | | **3,766** | **5,708** | **104,082** |

Each row means that its value is nonnegative. Within a clause at least one row must hold. The text lists give the hypotheses used in the proofs, in primitive integer scaling. The Lean files ending in `Family.lean` verify specialization to the fixed systems in `Rows.lean`. The proof files share repeated subproofs.

[The system builder](certificates/check_mixed_layers.py) specifies the rational expressions in Section 9. [The checker](certificates/maximum_branches.py) follows the tree in [the compressed certificate](certificates/check_mixed_layers.json.gz). At a split it uses a row with maximal value among the stored rational representatives. The generated Lean proofs preserve those comparisons using a common positive denominator.

For development, `python -B -S scripts/export_lean.py` regenerates the derived files. The optional `--build` mode of the system builder searches for a replacement certificate and overwrites the compressed file after verification. It uses NumPy and SciPy's internal HiGHS interface. This search is unnecessary for any check above.

## Compile the manuscript

The source uses pdfLaTeX with AMS packages, Latin Modern, mathtools, geometry, microtype, booktabs, fancyhdr, xcolor and hyperref.

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error erdos52.tex
pdflatex -interaction=nonstopmode -halt-on-error erdos52.tex
pdflatex -interaction=nonstopmode -halt-on-error erdos52.tex
```
