module

public import Erdos52.Reduction.HighProfile
public import Erdos52.Reduction.InteriorProfile
public import Erdos52.Entropy.Guessing
public import Erdos52.Entropy.Observations
public import Erdos52.Entropy.Source
public import Erdos52.Entropy.Working

/-! The precise outstanding analytic input. The case split, both short
recurrences, compactness, and specialization are downstream of this
interface. No exact obstruction family is assumed here. -/
@[expose] public section
namespace Erdos52.Reduction

structure PathEstimates (p : Scalars) (N : ℝ) : Prop where
  base : p.Base N
  high : 2 ≤ p.t → p.Second N ∧ Approaches (High.Single p N)
  steps : p.t < 2 → p.FiveSteps N
  cap : p.t < 2 → p.q < 2 → 0 ≤ p.d
  interior : p.t < 2 → p.q < 2 → p.s < 2 →
    p.Second N ∧ p.TwoTests N ∧ Approaches (Interior.Single p N)

/-- Open: construct the limiting scalar data and the bounded approximate
single-term estimates from normalized experiments. Includes realizing
and coupling the observation laws, switching, cell selection and
endpoint comparisons. See Information.long_observation for absorption. -/
def PathInput : Prop :=
  Recovery.LabeledRecovery → ∀ N : ℝ, 1 < N → N < 15/2 →
    Information.Sources N → ∃ p : Scalars, PathEstimates p N

end Erdos52.Reduction
