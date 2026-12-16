module

public import Erdos52.Entropy.Density

/-! Tail and guessing estimates for a finite conditional code. The
candidate set may depend on the observed label. -/
@[expose] public noncomputable section
namespace Erdos52.Information.Law
open Finset
open scoped Classical
variable {Ω α β : Type} [Fintype Ω] (μ : Law Ω)

theorem density_tail_on (Y : Ω → β) (X : Ω → α) (hμ : ∀ i, 0 < μ.prob i)
    (S : α → Finset β) {d : ℝ} (hd : ∀ i, ((S (X i)).card : ℝ) ≤ d)
    (t : ℝ) :
    μ.mass (fun i => Y i ∈ S (X i) ∧ t ≤ μ.density Y X i) ≤ d * Real.exp (-t) := by
  let T (i : Ω) := (S (X i)).filter (fun y => t ≤ -Real.log ((μ.given X i).atom Y y))
  let f (i j : Ω) : ℝ := if Y j ∈ T i then 1 else 0
  have hf (i j : Ω) (h : X i = X j) : f i j = f j j := by
    simp only [f,T,μ.given_eq h,h]
  have hs (i : Ω) : (∑ j, (μ.given X i).prob j * f i j) ≤ d * Real.exp (-t) := by
    let ν := μ.given X i
    let U := T i ∪ univ.image Y
    have hU (j) : Y j ∈ U := mem_union_right _ (mem_image_of_mem _ (mem_univ j))
    change (∑ j, ν.prob j * (if Y j ∈ T i then 1 else 0)) ≤ _
    rw [← ν.fiber hU (fun y => if y ∈ T i then 1 else 0)]
    simp only [mul_ite,mul_one,mul_zero,← sum_filter]
    have hT : U.filter (fun y => y ∈ T i) = T i := by ext; simp [U]
    rw [hT]
    calc
      _ ≤ ∑ _y ∈ T i, Real.exp (-t) := by
        apply sum_le_sum
        intro y hy
        rcases (ν.atom_nonneg Y y).eq_or_lt with he|he
        · rw [← he]; exact (Real.exp_pos _).le
        have hl : t ≤ -Real.log (ν.atom Y y) := (mem_filter.mp hy).2
        exact (Real.exp_log he).symm.le.trans (Real.exp_le_exp.mpr (by linarith only [hl]))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        have ht : (T i).card ≤ (S (X i)).card := card_filter_le _ _
        exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr ht).trans (hd i))
          (Real.exp_pos _).le
  calc
    _ = ∑ i, μ.prob i * f i i := by
      apply sum_congr rfl
      intro i _
      have hi : Y i ∈ T i ↔ Y i ∈ S (X i) ∧ t ≤ μ.density Y X i := mem_filter
      split
      · rename_i he
        simp only [f,ite_eq_left (hi.mpr he),mul_one]
      · rename_i he
        simp only [f,ite_eq_right (mt hi.mp he),mul_zero]
    _ = _ := (μ.tower X hμ f hf).symm
    _ ≤ ∑ i, μ.prob i * (d * Real.exp (-t)) :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hs i) (μ.nonneg i))
    _ = _ := by rw [← sum_mul,μ.total,one_mul]

theorem density_tail (Y : Ω → β) (X : Ω → α) (hμ : ∀ i, 0 < μ.prob i)
    (S : α → Finset β) (hs : ∀ i, Y i ∈ S (X i))
    {d : ℝ} (hd : ∀ i, ((S (X i)).card : ℝ) ≤ Real.exp d) (u : ℝ) :
    μ.mass (fun i => d+u ≤ μ.density Y X i) ≤ Real.exp (-u) := by
  have ht := μ.density_tail_on Y X hμ S hd (d+u)
  rw [← Real.exp_add,show d + -(d+u) = -u by ring] at ht
  exact (μ.mass_mono (fun i hi => ⟨hs i,hi⟩)).trans ht

theorem guess_bound (Y : Ω → β) (X : Ω → α) (hμ : ∀ i, 0 < μ.prob i)
    (guess : α → β) (t : ℝ) :
    μ.mass (fun i => Y i = guess (X i)) ≤
      μ.mass (fun i => μ.density Y X i < t) + Real.exp (-t) := by
  have ht := μ.density_tail_on Y X hμ (fun x => {guess x}) (d := 1) (by simp) t
  rw [one_mul] at ht
  apply le_trans _ (add_le_add le_rfl ht)
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases he : Y i = guess (X i) <;> by_cases hl : μ.density Y X i < t <;>
    simp [he,hl,← not_lt,not_lt.mpr (μ.nonneg i)]

end Erdos52.Information.Law
