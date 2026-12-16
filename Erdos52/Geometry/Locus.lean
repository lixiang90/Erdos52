module

public import Erdos52.Geometry.Selection
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.MvPolynomial.Rename

/-! Prime ideals for the normalized tuples. We work in the affine chart
u₀ = -1 and retain all b other coordinates. Polynomial tests over ℚ are
simultaneously realized on arbitrary high rows by Noetherianity. -/
@[expose] public noncomputable section
namespace Erdos52.Geometry
open Filter Finset
open scoped Classical
variable {b k l : ℕ}

abbrev Test (b k : ℕ) := MvPolynomial (Fin k × Fin b) ℚ

def chart (u : Fin k → Point b) (ij : Fin k × Fin b) : ℚ :=
  -(u ij.1 ij.2.succ : ℚ) / (u ij.1 0 : ℚ)

def evaluate (u : Fin k → Point b) : Test b k →+* ℚ := MvPolynomial.eval (chart u)

namespace ArrayData
variable (A : ArrayData b)

def vanishingIdeal {α R : Type} [CommRing R] (U : Ultrafilter α) (ev : α → R →+* ℚ) :
    Ideal R where
  carrier := {p | ∀ᶠ w in U.toFilter, ev w p = 0}
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    filter_upwards [hp,hq] with w hw hw'
    rw [map_add,hw,hw',add_zero]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq,map_zero,eventually_true]
  smul_mem' := by
    intro p q hq
    simp only [Set.mem_ofPred_eq] at hq ⊢
    filter_upwards [hq] with w hw
    rw [smul_eq_mul,map_mul,hw,mul_zero]

def locus (k : ℕ) : Ideal (Test b k) :=
  vanishingIdeal (A.samples k) (fun w => evaluate w.2)

theorem mem_locus (p : Test b k) : p ∈ A.locus k ↔
    ∀ᶠ w in (A.samples k).toFilter, evaluate w.2 p = 0 := Iff.rfl

theorem prime_locus (k : ℕ) : (A.locus k).IsPrime := by
  rw [Ideal.isPrime_iff,Ideal.ne_top_iff_one,mem_locus]
  constructor
  · intro he
    obtain ⟨w,hw⟩ := he.exists
    exact one_ne_zero ((map_one (evaluate w.2)).symm.trans hw)
  · intro p q
    simp only [mem_locus,map_mul,mul_eq_zero,Ultrafilter.eventually_or,imp_self]

/-- The coordinate ring maps for increasing projections are injective
on the quotients, expressed here as equality of contracted ideals. -/
theorem contraction (e : Fin l → Fin k) (he : StrictMono e) (p : Test b l) :
    MvPolynomial.rename (Prod.map e id) p ∈ A.locus k ↔ p ∈ A.locus l := by
  rw [mem_locus,mem_locus,← A.samples_project e he (fun w => evaluate w.2 p = 0)]
  simp only [evaluate,MvPolynomial.eval_rename]
  rfl

theorem membership (k : ℕ) :
    ∀ᶠ w in (A.samples k).toFilter, A.locus k ≤ RingHom.ker (evaluate w.2) := by
  obtain ⟨s,hs⟩ := Ideal.fg_of_isNoetherianRing (A.locus k)
  have he : Ideal.span (s : Set (Test b k)) = A.locus k := hs
  have hz : ∀ᶠ w in (A.samples k).toFilter, ∀ p : s, evaluate w.2 p.val = 0 := by
    apply eventually_all.mpr
    intro p
    apply (A.mem_locus p.val).mp
    rw [← he]
    exact Ideal.subset_span p.property
  filter_upwards [hz] with w hw
  rw [← he,Ideal.span_le]
  exact fun p hp => hw ⟨p,hp⟩

theorem avoidance (p : Test b k) (h : p ∉ A.locus k) :
    ∀ᶠ w in (A.samples k).toFilter, evaluate w.2 p ≠ 0 :=
  Ultrafilter.eventually_not.mpr h

/-- Realization is uniform in the height cutoff once the open set is fixed. -/
theorem realize (r : ℕ) (p : Test b k) (hp : p ∉ A.locus k) :
    ∃ w : Sample b k, r ≤ w.1 ∧ Ordered (A.row w.1) w.2 ∧
      A.locus k ≤ RingHom.ker (evaluate w.2) ∧ evaluate w.2 p ≠ 0 :=
  ((A.samples_large k r).and ((A.samples_ordered k).and
    ((A.membership k).and (A.avoidance p hp)))).exists

end ArrayData
end Erdos52.Geometry
