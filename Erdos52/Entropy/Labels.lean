module

public import Erdos52.Entropy.Uniform

/-! Conditioning on a label of the first input preserves fresh noise.
The cost of marking a bad event is at most log 2. -/
@[expose] public noncomputable section
namespace Erdos52.Information.Law
open Finset
open scoped Classical
variable {Ω Λ α β ι : Type} [Fintype Ω] [Fintype Λ] (μ : Law Ω) (ν : Law Λ)

theorem given_first (X : Ω → α) {i : Ω} {j : Λ} (hi : 0 < μ.prob i) (hj : 0 < ν.prob j) :
    (μ.independent ν).given (X ∘ Prod.fst) (i,j) = (μ.given X i).independent ν := by
  have hx : (μ.independent ν).atom (X ∘ Prod.fst) (X i) = μ.atom X (X i) := by
    simpa [atom,mass,ν.total] using
      μ.product_expectation ν (fun k => if X k = X i then 1 else 0) (fun _ => 1)
  have he {p q : Law (Ω × Λ)} (h : p.prob = q.prob) : p = q := by cases p; cases q; congr
  apply he
  funext w
  have hp : 0 < (μ.independent ν).prob (i,j) := mul_pos hi hj
  rw [given_prob _ hp]
  change _ / (μ.independent ν).atom (X ∘ Prod.fst) (X i) =
    (μ.given X i).prob w.1 * ν.prob w.2
  rw [hx,given_prob _ hi,div_mul_eq_mul_div]
  by_cases h : X w.1 = X i <;> simp [independent,h]

theorem cond_product (O : Ω × Λ → β) (X : Ω → α)
    (hm : ∀ i, 0 < μ.prob i) (hn : ∀ j, 0 < ν.prob j) :
    (μ.independent ν).cond O (X ∘ Prod.fst) =
    ∑ i, μ.prob i * ((μ.given X i).independent ν).entropy O := by
  rw [cond_average _ O _ (fun w => mul_pos (hm w.1) (hn w.2))]
  have h (w : Ω × Λ) : (μ.independent ν).given (X ∘ Prod.fst) w =
      (μ.given X w.1).independent ν := μ.given_first ν X (hm w.1) (hn w.2)
  simp_rw [h]
  simpa only [mul_one,ν.total] using μ.product_expectation ν
    (fun i => ((μ.given X i).independent ν).entropy O) (fun _ => 1)

theorem add_mark (Y : Ω → β) (X : Ω → α) (P : Ω → Prop) :
    μ.cond Y X ≤ μ.cond Y (pair X (mark P)) + Real.log 2 := by
  have h1 : μ.entropy (pair Y X) ≤ μ.entropy (pair Y (pair X (mark P))) := by
    apply entropy_right
    intro i j he
    simp only [pair,Prod.mk.injEq] at *
    exact ⟨he.1,he.2.1⟩
  have h2 := μ.subadditive X (mark P)
  have h3 : μ.entropy (mark P) ≤ Real.log 2 := by
    have h (i) : mark P i ∈ ({0,1} : Finset ℤ) := by
      by_cases hi : P i <;> simp [mark,hi]
    simpa using μ.entropy_le_log h (by decide)
  unfold cond
  linarith only [h1,h2,h3]

theorem coords [Fintype ι] (X : Ω → ι → ℚ) :
    μ.entropy X ≤ ∑ j, μ.entropy (fun i => X i j) := by
  let partialX := fun (S : Finset ι) i j => if j ∈ S then X i j else 0
  have aux (S : Finset ι) :
      μ.entropy (partialX S) ≤ ∑ j ∈ S, μ.entropy (fun i => X i j) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [sum_empty,μ.entropy_const_mass _ (c := 1)
        (fun i => μ.mass_all (fun j => by simp [partialX])),Real.log_one,neg_zero]
    | @insert j S hj ih =>
      rw [sum_insert hj]
      apply le_trans _ ((μ.subadditive (fun i => X i j) (partialX S)).trans (add_le_add le_rfl ih))
      apply entropy_right
      intro i k he
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      funext l
      by_cases hl : l = j
      · subst l
        simp [partialX,h1]
      · simpa [partialX,hl] using congrFun h2 l
  simpa [partialX] using aux univ

theorem cond_coords [Fintype ι] (X : Ω → ι → ℚ) (C : Ω → α) (L : ι → Ω → β)
    (hm : ∀ i, 0 < μ.prob i) (h : ∀ j, reads C (L j)) :
    μ.cond X C ≤ ∑ j, μ.cond (fun i => X i j) (L j) := by
  apply le_trans _ (sum_le_sum (fun j _ => μ.cond_mono (fun i => X i j) hm (h j)))
  simp_rw [μ.cond_average _ _ hm]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((μ.given C i).coords X) (μ.nonneg _)

end Erdos52.Information.Law
