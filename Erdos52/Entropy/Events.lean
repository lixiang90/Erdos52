module

public import Erdos52.Entropy.Density
public import Erdos52.Entropy.Labels

/-! Section 3.1. Recomputing conditional code lengths on an event of
mass γ costs at most (2/e + log 2)/γ in L¹. Conditional information
can therefore be small after restriction even when independence fails. -/
@[expose] public noncomputable section
namespace Erdos52.Information.Law
open Finset
open scoped Classical
variable {Ω α β γ : Type} [Fintype Ω] (μ : Law Ω)

theorem given_twice (B : Ω → γ) (X : Ω → α) {i : Ω} (hi : 0 < μ.prob i) :
    (μ.given B i).given X i = μ.given (pair X B) i := by
  have hb : 0 < μ.atom B (B i) := hi.trans_le (μ.atom_ge _ i)
  have hc : 0 < (μ.given B i).prob i := by
    rw [μ.given_prob hi,ite_eq_left rfl]
    exact div_pos hi hb
  have he {p q : Law Ω} (h : p.prob = q.prob) : p = q := by cases p; cases q; congr
  apply he
  funext j
  rw [given_prob _ hc,given_atom _ B X hi,μ.given_prob hi,μ.given_prob hi]
  by_cases hx : X j = X i
  · rw [ite_eq_left hx,div_div_div_cancel_right₀ hb.ne']
    simp [pair,hx]
  · simp [pair,hx]

theorem mark_mass {P : Ω → Prop} {i : Ω} (hi : P i) :
    μ.atom (mark P) (mark P i) = μ.mass P := by
  apply sum_congr rfl
  intro j _
  by_cases hj : P j <;> simp [mark,hi,hj]

theorem restrict_density (Y : Ω → β) (X : Ω → α) (hμ : ∀ i, 0 < μ.prob i)
    {P : Ω → Prop} {i : Ω} (hi : P i) :
    let ν := μ.given (mark P) i
    (∑ j, ν.prob j * |ν.density Y X j - μ.density Y X j|) ≤
      (2 / Real.exp 1 + Real.log 2) / μ.mass P := by
  let ν := μ.given (mark P) i
  let C := pair X (mark P)
  have hd := μ.density_abs Y (X := C) (Z := X) hμ
    (fun _ _ e => (Prod.mk.inj e).1)
  have hc := μ.add_mark Y X P
  have hp : 0 < μ.mass P := by
    rw [← μ.mark_mass hi]
    exact (hμ i).trans_le (μ.atom_ge _ i)
  apply (le_div_iff₀ hp).mpr
  rw [sum_mul]
  refine le_trans (b := ∑ j, μ.prob j * |μ.density Y C j - μ.density Y X j|) ?_ ?_
  · apply sum_le_sum
    intro j _
    change ν.prob j * |ν.density Y X j - _| * _ ≤ _
    have hj := μ.given_prob (X := mark P) (hμ i) j
    rw [μ.mark_mass hi] at hj
    change ν.prob j = _ at hj
    rw [hj]
    by_cases he : mark P j = mark P i
    · have heq : ν.density Y X j = μ.density Y C j := by
        have hh : ν = μ.given (mark P) j := μ.given_eq he.symm
        rw [hh,density,μ.given_twice _ _ (hμ j)]
        rfl
      rw [ite_eq_left he,heq,mul_right_comm,div_mul_cancel₀ _ hp.ne']
    · rw [ite_eq_right he,zero_div,zero_mul,zero_mul]
      exact mul_nonneg (μ.nonneg _) (abs_nonneg _)
  · exact hd.trans (by unfold C; linarith only [hc])

/-- A zero conditional information density before restriction gives
a uniform bound on its absolute expectation in the restricted law. -/
theorem restrict_information (Y : Ω → β) (X : Ω → α) (Z : Ω → γ)
    (hμ : ∀ i, 0 < μ.prob i)
    (hind : ∀ j, μ.density Y X j = μ.density Y (pair Z X) j)
    {P : Ω → Prop} {i : Ω} (hi : P i) :
    let ν := μ.given (mark P) i
    (∑ j, ν.prob j * |ν.density Y X j - ν.density Y (pair Z X) j|) ≤
      2 * ((2 / Real.exp 1 + Real.log 2) / μ.mass P) := by
  let ν := μ.given (mark P) i
  rw [two_mul]
  apply le_trans _ (add_le_add (μ.restrict_density Y X hμ hi)
    (μ.restrict_density Y (pair Z X) hμ hi))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← mul_add,hind j,abs_sub_comm (ν.density Y (pair Z X) j) (μ.density Y (pair Z X) j)]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (ν.nonneg _)

end Erdos52.Information.Law
