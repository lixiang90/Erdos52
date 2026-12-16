module

public import Erdos52.Entropy.Coding

/-! Two finite coding estimates for the loss on adding independent integer
variables. The allowed extra mass avoids a separate binary entropy estimate. -/
@[expose] public noncomputable section
namespace Erdos52.Information.Law
open Finset
open scoped Classical
variable {Ω Λ : Type} [Fintype Ω] [Fintype Λ] (μ : Law Ω) (ν : Law Λ)

def flag (a x : ℤ) : ℝ := if x = a then 0 else 1

theorem atom_pos {X : Ω → ℤ} (hp : ∀ i, 0 < μ.prob i)
    {x : ℤ} (hx : x ∈ univ.image X) : 0 < μ.atom X x := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact (hp i).trans_le (μ.atom_ge _ _)

theorem miss_cost (X : Ω → ℤ) (Y : Λ → ℤ) (a : ℤ) (k : ℝ) :
    ∑ i : Ω × Λ, (μ.independent ν).prob i *
      (flag a (X i.1) * (k - Real.log (ν.atom Y (Y i.2)))) =
      μ.miss X a * (k + ν.entropy Y) := by
  rw [product_expectation μ ν (fun i => flag a (X i))
    (fun j => k - Real.log (ν.atom Y (Y j)))]
  change (∑ i, μ.prob i * (if X i = a then (0 : ℝ) else 1)) *
    (∑ j, ν.prob j * (k - Real.log (ν.atom Y (Y j)))) = _
  rw [miss_sum]
  simp_rw [sub_eq_add_neg,mul_add,sum_add_distrib]
  rw [← sum_mul,ν.total,one_mul,mul_add]
  rfl

theorem miss_cost_rev (X : Ω → ℤ) (Y : Λ → ℤ) (b : ℤ) (k : ℝ) :
    ∑ i : Ω × Λ, (μ.independent ν).prob i *
      ((k - Real.log (μ.atom X (X i.1))) * flag b (Y i.2)) =
      (k + μ.entropy X) * ν.miss Y b := by
  rw [product_expectation μ ν (fun i => k - Real.log (μ.atom X (X i)))
    (fun j => flag b (Y j))]
  unfold flag
  rw [miss_sum]
  simp_rw [sub_eq_add_neg,mul_add,sum_add_distrib]
  rw [← sum_mul,μ.total,one_mul]
  rfl

theorem translate_right (X : Ω → ℤ) (Y : Λ → ℤ) (s : Finset ℤ) (b : ℤ) :
    ∑ x ∈ s, μ.sumProb ν X Y (x+b) ≤ 1 := by
  simpa [add_comm b] using μ.translate_le ν X Y s b

theorem one_miss (X : Ω → ℤ) (Y : Λ → ℤ) (a : ℤ)
    (hn : ∀ j, 0 < ν.prob j) (d : ℝ) (hd : 0 < d) :
    μ.entropy X + ν.entropy Y ≤ (μ.independent ν).entropy (plus X Y) +
      μ.miss X a * (-Real.log d + ν.entropy Y) + d := by
  rw [← miss_cost]
  apply μ.sum_coding ν X Y (fun x y => flag a x * (-Real.log d - Real.log (ν.atom Y y)))
  let S := univ.image X
  let T := univ.image Y
  let R := μ.sumProb ν X Y
  have hR (z) : 0 ≤ R z := (μ.independent ν).atom_nonneg _ _
  apply le_trans (b := ∑ x ∈ S, ∑ y ∈ T,
    ((if x = a then R (a+y) else 0) + R (x+y) * (d * ν.atom Y y)))
  · refine sum_le_sum fun x _ => sum_le_sum fun y hy => ?_
    by_cases h : x = a
    · subst x
      simp only [flag,ite_true,zero_mul,neg_zero,Real.exp_zero,mul_one]
      exact le_add_of_nonneg_right (mul_nonneg (hR _) (mul_nonneg hd.le (ν.atom_nonneg _ _)))
    · have hp := ν.atom_pos hn hy (X := Y)
      simp only [flag,h,↓reduceIte,zero_add,one_mul,neg_sub,sub_neg_eq_add,
        Real.exp_add,Real.exp_log hp,Real.exp_log hd]
      exact le_of_eq (by ring)
  · simp_rw [sum_add_distrib]
    apply add_le_add
    · rw [sum_comm]
      apply le_trans _ (μ.translate_le ν X Y T a)
      apply sum_le_sum
      intro y _
      rw [sum_ite_eq']
      split <;> [exact le_rfl; exact hR _]
    · rw [sum_comm]
      have ht (i) : Y i ∈ T := mem_image_of_mem _ (mem_univ _)
      calc
        _ ≤ ∑ y ∈ T, d * ν.atom Y y := by
          apply sum_le_sum
          intro y _
          rw [← sum_mul]
          exact mul_le_of_le_one_left (mul_nonneg hd.le (ν.atom_nonneg _ _))
            (μ.translate_right ν X Y S y)
        _ = d := by rw [← mul_sum,ν.atom_sum ht,mul_one]

/-- The main pair costs nothing. A single miss is charged log 2 plus
the surprisal of the other symbol. Two misses pay both charges. -/
theorem two_misses (X : Ω → ℤ) (Y : Λ → ℤ) (a b : ℤ)
    (hm : ∀ i, 0 < μ.prob i) (hn : ∀ j, 0 < ν.prob j) :
    μ.entropy X + ν.entropy Y ≤ (μ.independent ν).entropy (plus X Y) +
      (μ.miss X a * (Real.log 2 + ν.entropy Y) +
      (Real.log 2 + μ.entropy X) * ν.miss Y b) + μ.miss X a := by
  rw [← miss_cost,← miss_cost_rev,← sum_add_distrib]
  simp_rw [← mul_add]
  apply μ.sum_coding ν X Y (fun x y => flag a x * (Real.log 2 - Real.log (ν.atom Y y)) +
    (Real.log 2 - Real.log (μ.atom X x)) * flag b y)
  let S := univ.image X
  let T := univ.image Y
  let R := μ.sumProb ν X Y
  have hR (z) : 0 ≤ R z := (μ.independent ν).atom_nonneg _ _
  have h1 (z) : R z ≤ 1 := (μ.independent ν).atom_le _ _
  have h2 (p : ℝ) (hp : 0 < p) :
      Real.exp (-(Real.log 2 - Real.log p)) = p / 2 := by
    rw [neg_sub,Real.exp_sub,Real.exp_log hp,Real.exp_log (by norm_num : (0:ℝ)<2)]
  apply le_trans (b := ∑ x ∈ S, ∑ y ∈ T,
    (((if x = a then R (a+y) / 2 else 0) + (if y = b then R (x+b) / 2 else 0)) +
      (if x = a then 0 else μ.atom X x) * ν.atom Y y))
  · refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
    have hp := μ.atom_pos hm hx (X := X)
    have hq := ν.atom_pos hn hy (X := Y)
    rw [neg_add,Real.exp_add]
    by_cases ex : x = a <;> by_cases ey : y = b
    · subst x; subst y
      simp [flag,R]
    · subst x
      simp only [flag,ey,↓reduceIte,zero_mul,mul_one,Real.exp_zero,neg_zero,one_mul,
        add_zero,h2 _ hp]
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (μ.atom_le X a) (by norm_num : (0:ℝ) ≤ 2)) (hR (a+y))).trans (le_of_eq (by ring))
    · subst y
      simp only [flag,ex,↓reduceIte,mul_zero,one_mul,Real.exp_zero,neg_zero,mul_one,
        zero_add,h2 _ hq]
      apply le_add_of_le_of_nonneg _ (mul_nonneg hp.le hq.le)
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (ν.atom_le Y b) (by norm_num : (0:ℝ) ≤ 2)) (hR (x+b))).trans (le_of_eq (by ring))
    · simp only [flag,ex,ey,↓reduceIte,mul_one,one_mul,zero_add,h2 _ hp,h2 _ hq]
      have he := mul_le_of_le_one_left (mul_nonneg hp.le hq.le) (h1 (x+y))
      change R (x+y) * _ ≤ _
      nlinarith only [he,mul_nonneg hp.le hq.le]
  · simp_rw [sum_add_distrib]
    apply add_le_add
    · have hf (s : Finset ℤ) (c : ℤ) (r : ℝ) (hr : 0 ≤ r) :
          (∑ i ∈ s, if i = c then r / 2 else 0) ≤ r / 2 := by
        rw [sum_ite_eq']
        split <;> [exact le_rfl; positivity]
      have hL : (∑ x ∈ S, ∑ y ∈ T, if x = a then R (a+y) / 2 else 0) ≤ 1 / 2 := by
        rw [sum_comm]
        apply (sum_le_sum (fun y _ => hf S a _ (hR (a+y)))).trans
        simp only [div_eq_mul_inv,← sum_mul]
        rw [← div_eq_mul_inv,← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (μ.translate_le ν X Y T a) (by norm_num)
      have hU : (∑ x ∈ S, ∑ y ∈ T, if y = b then R (x+b) / 2 else 0) ≤ 1 / 2 := by
        apply (sum_le_sum (fun x _ => hf T b _ (hR (x+b)))).trans
        simp only [div_eq_mul_inv,← sum_mul]
        rw [← div_eq_mul_inv,← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (μ.translate_right ν X Y S b) (by norm_num)
      linarith only [hL,hU]
    · have ht (i) : Y i ∈ T := mem_image_of_mem _ (mem_univ _)
      have hs (i) : X i ∈ S := mem_image_of_mem _ (mem_univ _)
      rw [← sum_mul_sum,ν.atom_sum ht,mul_one]
      have h : (∑ x ∈ S, if x = a then 0 else μ.atom X x) = μ.miss X a := by
        rw [← μ.miss_sum X a,← μ.fiber hs (fun x => if x = a then 0 else 1)]
        simp
      exact h.le

end Erdos52.Information.Law
