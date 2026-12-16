module

public import Erdos52.Mixed
public import Erdos52.Information
public import Erdos52.HighFamily
public import Erdos52.CutQFamily
public import Erdos52.CutSFamily
public import Erdos52.InteriorFamily
public import Erdos52.High
public import Erdos52.CutQ
public import Erdos52.CutS
public import Erdos52.Interior

/-!
The four concrete obstruction systems are unconditionally inconsistent.
The analytic implication in EntropyReduction is a hypothesis. Its proposed
proof is in the manuscript. No axiom is introduced to assert it.
-/
@[expose] public section

namespace Erdos52

def Obstruction : Prop :=
  (∃ v : ℕ → ℝ, High.Model v) ∨
  (∃ v : ℕ → ℝ, CutQ.Model v) ∨
  (∃ v : ℕ → ℝ, CutS.Model v) ∨
  (∃ v : ℕ → ℝ, Interior.Model v)

theorem no_obstruction : ¬ Obstruction := by
  rintro (⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩)
  · exact High.impossible h
  · exact CutQ.impossible h
  · exact CutS.impossible h
  · exact Interior.impossible h

def FamilyAt (N : ℝ) : Prop :=
  (∃ v : ℕ → ℝ, High.Family v N) ∨
  (∃ v : ℕ → ℝ, CutQ.Family v N) ∨
  (∃ v : ℕ → ℝ, CutS.Family v N) ∨
  (∃ v : ℕ → ℝ, Interior.Family v N)

/-- The threshold is obtained by specializing symbolic rows and applying
the certificates. The endpoint N = 29/4 is included in the exclusion. -/
theorem threshold {N : ℝ} (h : FamilyAt N) : 29 / 4 < N := by
  by_contra! hn
  apply no_obstruction
  rcases h with ⟨v,s⟩ | ⟨v,s⟩ | ⟨v,s⟩ | ⟨v,s⟩
  · exact Or.inl ⟨v, High.specialize s hn⟩
  · exact Or.inr (Or.inl ⟨v, CutQ.specialize s hn⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨v, CutS.specialize s hn⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨v, Interior.specialize s hn⟩))

/-- Unformalized input. For the row definitions and the proposed reduction
from the geometric hypothesis, see the accompanying paper. The cutoff 2/15
ensures N < 15/2 in the reduction and is independent of the test value. -/
def EntropyReduction : Prop :=
  ∀ x : ℝ, 2 / 15 < x → x < 1 → LargeExamples x → FamilyAt (1 / x)

theorem sum_product (reduction : EntropyReduction) : Bound := by
  apply from_no_examples
  intro x hx hx' examples
  have h := threshold (reduction x (by linarith) hx' examples)
  have hx0 : 0 < x := by linarith
  have h' := (lt_div_iff₀ hx0).mp h
  linarith

end Erdos52
