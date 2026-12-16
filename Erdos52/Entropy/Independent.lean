module

public import Erdos52.Entropy.Shannon

/-! Products, independent outputs, and the finite cost of labels. -/
@[expose] public noncomputable section
namespace Erdos52.Information.Law
open Finset
open scoped Classical
variable {Ω Λ α β : Type} [Fintype Ω] [Fintype Λ] (μ : Law Ω) (ν : Law Λ)

def independent : Law (Ω × Λ) where
  prob i := μ.prob i.1 * ν.prob i.2
  nonneg i := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  total := by rw [Fintype.sum_prod_type,← sum_mul_sum,μ.total,ν.total,mul_one]

theorem joint_atom (X : Ω → α) (Y : Λ → β) (x : α) (y : β) :
    (μ.independent ν).atom (fun i => (X i.1, Y i.2)) (x,y) =
      μ.atom X x * ν.atom Y y := by
  unfold atom mass
  rw [Fintype.sum_prod_type,sum_mul_sum]
  refine sum_congr rfl (fun i _ => sum_congr rfl fun j _ => ?_)
  by_cases hi : X i = x <;> by_cases hj : Y j = y <;> simp [hi,hj,independent]

theorem joint_entropy (X : Ω → α) (Y : Λ → β) :
    (μ.independent ν).entropy (fun i => (X i.1,Y i.2)) = μ.entropy X + ν.entropy Y := by
  let s := univ.image X
  let t := univ.image Y
  have hs (i) : X i ∈ s := mem_image_of_mem X (mem_univ _)
  have ht (j) : Y j ∈ t := mem_image_of_mem Y (mem_univ _)
  have hu (i : Ω × Λ) : (X i.1,Y i.2) ∈ s ×ˢ t := mem_product.mpr ⟨hs _,ht _⟩
  rw [entropy_fiber _ (X := fun i : Ω × Λ => (X i.1,Y i.2)) hu, sum_product]
  conv_rhs =>
    rw [μ.entropy_fiber hs,ν.entropy_fiber ht]
    arg 1
    rw [← mul_one (∑ x ∈ s, _),← ν.atom_sum ht, sum_mul_sum]
  conv_rhs =>
    arg 2
    rw [← one_mul (∑ y ∈ t, _),← μ.atom_sum hs, sum_mul_sum]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [joint_atom]
  by_cases hx : μ.atom X x = 0
  · simp [hx]
  by_cases hy : ν.atom Y y = 0
  · simp [hy]
  rw [Real.log_mul hx hy]
  ring

theorem entropy_lower {X : Ω → α} {c : ℝ} (h : ∀ i, μ.atom X (X i) ≤ c) :
    -Real.log c ≤ μ.entropy X := by
  calc
    _ = ∑ i, μ.prob i * (-Real.log c) := by rw [← sum_mul,μ.total,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      rcases (μ.nonneg i).eq_or_lt with he|he
      · simp [← he]
      apply mul_le_mul_of_nonneg_left _ he.le
      exact neg_le_neg (Real.log_le_log (he.trans_le (μ.atom_ge X i)) (h i))

theorem entropy_right {X : Ω → α} {Y : Ω → β} (h : ∀ i j, X i = X j → Y i = Y j) :
    μ.entropy Y ≤ μ.entropy X := by
  apply sum_le_sum
  intro i _
  rcases (μ.nonneg i).eq_or_lt with he|he
  · simp [← he]
  apply mul_le_mul_of_nonneg_left _ he.le
  exact neg_le_neg (Real.log_le_log (he.trans_le (μ.atom_ge X i))
    (μ.mass_mono (fun j => h j i)))

theorem atom_of_injective {X : Ω → α} (h : Function.Injective X) (i : Ω) :
    μ.atom X (X i) = μ.prob i := by
  unfold atom mass
  simp [h.eq_iff]

end Erdos52.Information.Law
