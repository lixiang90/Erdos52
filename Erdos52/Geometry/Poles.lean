module

public import Erdos52.Geometry.Wronskian
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.Order.GroupWithZero.WithZero

/-! Local determinant estimates. Write the multiplicative valuation as
exp(−ord), so zero entries require no separate treatment. -/
@[expose] public noncomputable section
namespace Erdos52.Geometry.Differential
open Finset WithZero
open scoped Classical
variable {K J : Type} [Field K] {b : ℕ}

abbrev OrderValue := WithZero (Multiplicative ℤ)

def budget (i a : ℕ) : ℤ := ((2*i-1 : ℕ) : ℤ) * a

theorem budget_mono {i j : ℕ} (h : i ≤ j) (a : ℕ) : budget i a ≤ budget j a := by
  unfold budget
  exact mul_le_mul_of_nonneg_right (by omega) (by omega)

theorem budget_sum (b a : ℕ) :
    ∑ i : Fin b, budget i.val a = ((b-1 : ℕ) : ℤ)^2 * a := by
  rw [Fin.sum_univ_eq_sum_range (fun i => budget i a)]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ,ih]
    cases b with
    | zero => simp [budget]
    | succ b =>
      rw [budget,show 2*(b+1)-1 = 2*b+1 by omega]
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
      ring

theorem prod_exp {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, exp (f i) = exp (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => rw [prod_insert h,sum_insert h,ih,exp_add]

variable (v : Valuation K OrderValue)

/-- Every permutation uses every derivative order exactly once. -/
theorem det_bound (M : Matrix (Fin b) (Fin b) K) (a : ℕ)
    (h : ∀ i j, v (M i j) ≤ exp (budget i.val a)) :
    v M.det ≤ exp (((b-1 : ℕ) : ℤ)^2 * a) := by
  rw [Matrix.det_apply']
  apply v.map_sum_le
  intro σ _
  have hs : v (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he <;> simp [he]
  rw [v.map_mul,hs,one_mul,map_prod]
  apply (prod_le_prod (fun i _ => h (σ i) i)).trans
  rw [prod_exp,Equiv.sum_comp σ (fun j => budget j.val a),budget_sum]

/-- The top form pays for all block determinants simultaneously. -/
theorem section_bound {ι : Type} [Fintype ι] (M : ι → Matrix (Fin b) (Fin b) K)
    (a : ι → ℕ) (ω : K) (hω : v ω ≤ exp (-(∑ i, (a i : ℤ))))
    (h : ∀ l i j, v (M l i j) ≤ exp (budget i.val (a l))) :
    v (ω ^ ((b-1)^2) * ∏ l, (M l).det) ≤ 1 := by
  let n := (b-1)^2
  let s := ∑ i, (a i : ℤ)
  have hw : v (ω ^ n) ≤ exp (n • -s) := by
    rw [v.map_pow,exp_nsmul]
    exact pow_le_pow_left₀ zero_le hω n
  rw [v.map_mul,map_prod]
  apply (mul_le_mul hw (prod_le_prod (fun l _ => det_bound v (M l) (a l) (h l))) zero_le zero_le).trans
  rw [prod_exp,← mul_sum,← exp_add,nsmul_eq_mul]
  have he : (n:ℤ) * -s + ((b-1 : ℕ) : ℤ)^2 * ∑ i, (a i : ℤ) = 0 := by
    unfold n s
    rw [Nat.cast_pow]
    ring
  rw [he,exp_zero]

variable [Algebra ℚ K] (D : J → Derivation ℚ K K) (u : Fin b → K)

/-- The first derivative costs a. Each subsequent derivative costs at
most 2a. The hypotheses apply to the normalized entries along words
only, so the a = 0 case requires stability only on reachable entries. -/
structure LocalControl (a : ℕ) : Prop where
  nonzero : ∀ i, u i ≠ 0
  first : ∀ l i, v (D l (u i) / u i) ≤ exp (a : ℤ)
  next : ∀ l i (w : List J), w ≠ [] →
    v (row D u w i / u i) ≤ exp (budget w.length a) →
    v (D l (row D u w i) / u i) ≤ exp (budget w.length a + 2*(a:ℤ))

theorem entry_bound {a : ℕ} (h : LocalControl v D u a) (w : List J) (i : Fin b) :
    v (row D u w i / u i) ≤ exp (budget w.length a) := by
  induction w with
  | nil => simp [row,div_self (h.nonzero i),budget]
  | cons l w ih =>
    rcases w with _|⟨j,w⟩
    · simpa [row,budget] using h.first l i
    · apply (h.next l i (j::w) (by simp) ih).trans
      apply exp_le_exp.mpr
      have he : 2*(l::j::w).length - 1 = 2*(j::w).length - 1 + 2 := by simp; omega
      rw [budget,budget,he]
      push_cast
      exact le_of_eq (by ring)

theorem normalized_minor {a : ℕ} (h : LocalControl v D u a)
    (w : Fin b → List J) (hw : ∀ i, (w i).length ≤ i.val) :
    v (Matrix.of (fun i j => row D u (w i) j / u j)).det ≤ exp (((b-1 : ℕ) : ℤ)^2 * a) :=
  det_bound v _ a (fun i j => (entry_bound v D u h (w i) j).trans
    (exp_le_exp.mpr (budget_mono (hw i) a)))

end Erdos52.Geometry.Differential
