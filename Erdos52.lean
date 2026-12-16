module

public import Erdos52.Geometry.Resolution
public import Erdos52.Geometry.Poles
public import Erdos52.Reduction.Paths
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
EntropyReduction is proved below relative to Hypothesis G and PathInput.
Theorem A with ResolutionInput suffices for G. Both remaining inputs are
explicit arguments, each with a separate Lean definition.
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

/-- Intermediate statement. For the row definitions and the proposed reduction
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

open Reduction

theorem family_of_estimates {p : Scalars} {N : ℝ} (h : PathEstimates p N) :
    FamilyAt N := by
  rcases le_or_gt 2 p.t with ht|ht
  · obtain ⟨hs,ha⟩ := h.high ht
    exact Or.inl (High.of_estimates h.base hs ht ha)
  have hw := h.steps ht
  rcases le_or_gt 2 p.q with hq|hq
  · exact Or.inr (Or.inl ⟨p.short,p.cutQ N h.base hw hq⟩)
  have hd := h.cap ht hq
  rcases le_or_gt 2 p.s with hs|hs
  · exact Or.inr (Or.inr (Or.inl ⟨p.short,p.cutS N h.base hw hd hs⟩))
  obtain ⟨h₂,hx,ha⟩ := h.interior ht hq hs
  exact Or.inr (Or.inr (Or.inr (Interior.of_estimates h.base h₂ ht.le hd hx ha)))

theorem entropyReduction (g : Geometry.HypothesisG) (paths : PathInput) :
    EntropyReduction := by
  intro x hx hx' examples
  have hx0 : 0 < x := by linarith
  have hN : 1 < 1 / x := (lt_div_iff₀ hx0).mpr (by linarith)
  have hN' : 1 / x < 15 / 2 := (div_lt_iff₀ hx0).mpr (by linarith)
  obtain ⟨p,hp⟩ := paths (Recovery.labeled_recovery g) (1/x) hN hN'
    (Information.sources_of_examples hx0 examples)
  exact family_of_estimates hp

/-- The strongest assembled implication. ResolutionInput and PathInput
remain mathematical hypotheses, in addition to external Theorem A. -/
theorem sum_product_of_theorem_A
    (a : OAI.NumberTheory.Vojta.TruncatedHeightInequality)
    (resolution : Geometry.ResolutionInput) (paths : PathInput) : Bound :=
  sum_product (entropyReduction (Geometry.of_theorem_A a resolution) paths)

end Erdos52
