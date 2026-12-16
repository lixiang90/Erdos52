module

public import Erdos52.Information

/-! Finite probability laws, written so that a random variable is a function
on an arbitrary finite sample space. Zero-weight outcomes are allowed. -/
@[expose] public noncomputable section
namespace Erdos52.Information

open Finset
open scoped Classical
variable {Ω α : Type} [Fintype Ω]

structure Law (Ω : Type) [Fintype Ω] where
  prob : Ω → ℝ
  nonneg : ∀ i, 0 ≤ prob i
  total : ∑ i, prob i = 1

namespace Law
variable (μ : Law Ω)

def mass (P : Ω → Prop) : ℝ := ∑ i, if P i then μ.prob i else 0

theorem mass_nonneg (P : Ω → Prop) : 0 ≤ μ.mass P :=
  sum_nonneg fun i _ => by split <;> [exact μ.nonneg i; exact le_rfl]

theorem mass_all {P : Ω → Prop} (h : ∀ i, P i) : μ.mass P = 1 := by
  simp [mass,h,μ.total]

theorem mass_mono {P Q : Ω → Prop} (h : ∀ i, P i → Q i) : μ.mass P ≤ μ.mass Q := by
  apply sum_le_sum
  intro i _
  split
  · rename_i hi
    simp [h i hi]
  · split <;> [exact μ.nonneg i; exact le_rfl]

theorem mass_compl (P : Ω → Prop) : μ.mass P + μ.mass (fun i => ¬ P i) = 1 := by
  unfold mass
  rw [← sum_add_distrib,← μ.total]
  apply sum_congr rfl
  intro i _
  by_cases h : P i <;> simp [h]

theorem popular {P : Ω → Prop} {r : ℝ} (hr : 0 < r) (hm : r ≤ μ.mass P)
    (H : Finset α) (Q : α → Ω → Prop) (cover : ∀ i, P i → ∃ a ∈ H, Q a i)
    {B : ℝ} (hb : 0 < B) (hc : (H.card : ℝ) ≤ B) :
    ∃ a ∈ H, r / B ≤ μ.mass (Q a) := by
  have hsum : μ.mass P ≤ ∑ a ∈ H, μ.mass (Q a) := by
    unfold mass
    rw [sum_comm (s := H)]
    apply sum_le_sum
    intro i _
    have h0 (a : α) (_ : a ∈ H) : 0 ≤ if Q a i then μ.prob i else 0 := by
      split <;> [exact μ.nonneg i; exact le_rfl]
    split
    · rename_i hi
      obtain ⟨a,ha,hq⟩ := cover i hi
      simpa only [hq, ↓reduceIte] using single_le_sum h0 ha
    · exact sum_nonneg h0
  have hH : H.Nonempty := by
    by_contra! hn
    rw [hn,sum_empty] at hsum
    exact hr.not_ge (hm.trans hsum)
  obtain ⟨a,ha,hmax⟩ := exists_max_image H (fun a => μ.mass (Q a)) hH
  refine ⟨a,ha,(div_le_iff₀ hb).mpr ?_⟩
  have hu := sum_le_sum hmax
  rw [sum_const,nsmul_eq_mul,mul_comm] at hu
  exact (hm.trans hsum).trans (hu.trans (mul_le_mul_of_nonneg_left hc (μ.mass_nonneg _)))

/-- A convenient weak lower-tail estimate, also valid at W = 0. -/
theorem heavy {α W : ℝ} (ha : 0 < α) (ha' : α ≤ 1) (hW : 0 ≤ W)
    (f : Ω → ℝ) (hf : ∀ i, 0 ≤ f i) (hu : ∀ i, f i ≤ W)
    (h : α * W ≤ ∑ i, μ.prob i * f i) :
    α / 2 ≤ μ.mass (fun i => α * W / 2 ≤ f i) := by
  rcases hW.eq_or_lt with hw|hw
  · rw [μ.mass_all (fun i => by simpa [← hw] using hf i)]
    linarith
  let P := fun i => α * W / 2 ≤ f i
  have hi (i : Ω) : μ.prob i * f i ≤ μ.prob i * (α * W / 2) +
      (if P i then μ.prob i else 0) * W := by
    split
    · exact (mul_le_mul_of_nonneg_left (hu i) (μ.nonneg i)).trans
        (le_add_of_nonneg_left (mul_nonneg (μ.nonneg i) (by positivity)))
    · rename_i hp
      rw [zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hp) (μ.nonneg i)
  have he := h.trans (sum_le_sum (s := univ) (fun i _ => hi i))
  rw [sum_add_distrib,← sum_mul,← sum_mul,μ.total,one_mul] at he
  change α / 2 ≤ μ.mass P
  unfold mass
  apply le_of_mul_le_mul_right _ hw
  linarith only [he]

end Law
end Erdos52.Information
