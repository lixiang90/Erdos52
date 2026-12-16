module

public import Erdos52.Entropy.Condition

/-! Pointwise information densities in nats. Unlike monotonicity of
conditional entropy, these estimates also control the positive part
before passing to the limiting experiments. -/
@[expose] public noncomputable section
namespace Erdos52.Information.Law
open Finset
open scoped Classical
variable {Ω α β γ : Type} [Fintype Ω] (μ : Law Ω)

def density (Y : Ω → β) (X : Ω → α) (i : Ω) : ℝ :=
  -Real.log ((μ.given X i).atom Y (Y i))

theorem mean_density (Y : Ω → β) (X : Ω → α) (hμ : ∀ i, 0 < μ.prob i) :
    (∑ i, μ.prob i * μ.density Y X i) = μ.cond Y X := (μ.cond_formula Y X hμ).symm

theorem log_excess {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p → 0 < q) :
    p * max (-Real.log p - -Real.log q) 0 ≤ q / Real.exp 1 := by
  have h0 := div_nonneg hq (Real.exp_pos 1).le
  rcases hp.eq_or_lt with h|h
  · simpa [← h] using h0
  have hq' := hs h
  rw [mul_max_of_nonneg _ _ hp,mul_zero]
  refine max_le ?_ h0
  have hu := Real.log_le_sub_one_of_pos (div_pos (div_pos hq' (Real.exp_pos 1)) h)
  rw [Real.log_div (div_pos hq' (Real.exp_pos 1)).ne' h.ne',
    Real.log_div hq'.ne' (Real.exp_pos 1).ne',Real.log_exp] at hu
  rw [mul_comm,← le_div_iff₀ h]
  linarith

theorem code_excess (Y : Ω → β) (ν : Law Ω)
    (hs : ∀ y, 0 < μ.atom Y y → 0 < ν.atom Y y) :
    (∑ j, μ.prob j * max (-Real.log (μ.atom Y (Y j)) -
      -Real.log (ν.atom Y (Y j))) 0) ≤ 1 / Real.exp 1 := by
  have ht (j) : Y j ∈ univ.image Y := mem_image_of_mem _ (mem_univ j)
  rw [← μ.fiber ht (fun y => max (-Real.log (μ.atom Y y) - -Real.log (ν.atom Y y)) 0)]
  calc
    _ ≤ ∑ y ∈ univ.image Y, ν.atom Y y / Real.exp 1 :=
      sum_le_sum (fun y _ => log_excess (μ.atom_nonneg _ _) (ν.atom_nonneg _ _) (hs y))
    _ = _ := by simp only [div_eq_mul_inv,← sum_mul,ν.atom_sum ht]

/-- Adding labels increases conditional code length by at most 1/e
in expected positive part, independently of the size of the labels. -/
theorem density_excess (Y : Ω → β) {X : Ω → α} {Z : Ω → γ} (hμ : ∀ i, 0 < μ.prob i)
    (h : ∀ i j, X i = X j → Z i = Z j) :
    (∑ i, μ.prob i * max (μ.density Y X i - μ.density Y Z i) 0) ≤ 1 / Real.exp 1 := by
  let f (i j : Ω) := max (-Real.log ((μ.given X i).atom Y (Y j)) -
    -Real.log ((μ.given Z i).atom Y (Y j))) 0
  have hf (i j : Ω) (he : X i = X j) : f i j = f j j := by
    unfold f
    rw [μ.given_eq he,μ.given_eq (h i j he)]
  change (∑ i, μ.prob i * f i i) ≤ _
  rw [← μ.tower X hμ f hf]
  calc
    _ ≤ ∑ i, μ.prob i * (1 / Real.exp 1) := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        ((μ.given X i).code_excess Y (μ.given Z i) (μ.given_support Y hμ h i)) (μ.nonneg i)
    _ = _ := by rw [← sum_mul,μ.total,one_mul]

/-- Negligible conditional information allows dropping a label in L¹. -/
theorem density_abs (Y : Ω → β) {X : Ω → α} {Z : Ω → γ} (hμ : ∀ i, 0 < μ.prob i)
    (h : ∀ i j, X i = X j → Z i = Z j) :
    (∑ i, μ.prob i * |μ.density Y X i - μ.density Y Z i|) ≤
      2 / Real.exp 1 + (μ.cond Y Z - μ.cond Y X) := by
  have he (u v : ℝ) : |u-v| = 2 * max (u-v) 0 + (v-u) := by
    rcases le_total 0 (u-v) with hp|hp
    · rw [abs_of_nonneg hp,max_eq_left hp]; ring
    · rw [abs_of_nonpos hp,max_eq_right hp]; ring
  simp_rw [he,mul_add,mul_sub,mul_left_comm (μ.prob _) 2]
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,mean_density _ _ _ hμ,mean_density _ _ _ hμ]
  apply add_le_add_left
  simpa only [← mul_div_assoc,mul_one] using
    mul_le_mul_of_nonneg_left (μ.density_excess Y hμ h) (by norm_num : (0 : ℝ) ≤ 2)

end Erdos52.Information.Law
