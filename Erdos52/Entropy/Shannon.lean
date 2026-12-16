module

public import Erdos52.Entropy.Law

/-! Shannon entropy in nats. All bounds here hold before any limiting
argument. In particular the support bound needs no lower bound on the
smallest positive atom. -/
@[expose] public noncomputable section

namespace Erdos52.Information.Law
open Finset
open scoped Classical
variable {Ω α β : Type} [Fintype Ω] (μ : Law Ω)

def atom (X : Ω → α) (x : α) := μ.mass (fun i => X i = x)
def entropy (X : Ω → α) := ∑ i, μ.prob i * length μ.prob i X
def cond (X : Ω → α) (Y : Ω → β) := μ.entropy (pair X Y) - μ.entropy Y

theorem atom_nonneg (X : Ω → α) (x) : 0 ≤ μ.atom X x := μ.mass_nonneg _

theorem atom_ge (X : Ω → α) (i : Ω) : μ.prob i ≤ μ.atom X (X i) := by
  unfold atom mass
  have hn (j : Ω) (_ : j ∈ univ) :
      0 ≤ if X j = X i then μ.prob j else 0 := by
    split <;> [exact μ.nonneg j; exact le_rfl]
  simpa using single_le_sum hn (mem_univ i)

theorem fiber {X : Ω → α} {s : Finset α} (hs : ∀ i, X i ∈ s) (f : α → ℝ) :
    ∑ x ∈ s, μ.atom X x * f x = ∑ i, μ.prob i * f (X i) := by
  unfold atom mass
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem (X i) (hs i)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]

theorem atom_sum {X : Ω → α} {s : Finset α} (hs : ∀ i, X i ∈ s) :
    ∑ x ∈ s, μ.atom X x = 1 := by
  simpa [μ.total] using μ.fiber hs (fun _ => 1)

theorem entropy_fiber {X : Ω → α} {s : Finset α} (hs : ∀ i, X i ∈ s) :
    μ.entropy X = ∑ x ∈ s, μ.atom X x * (-Real.log (μ.atom X x)) :=
  (μ.fiber hs (fun x => -Real.log (μ.atom X x))).symm

theorem entropy_congr {X : Ω → α} {Y : Ω → β}
    (h : ∀ i j, X i = X j ↔ Y i = Y j) :
    μ.entropy X = μ.entropy Y := by
  apply sum_congr rfl
  exact fun i _ => congrArg (μ.prob i * ·) (length_eq (fun j => h j i))

theorem entropy_const_mass (X : Ω → α) {c : ℝ}
    (hc : ∀ i, μ.atom X (X i) = c) : μ.entropy X = -Real.log c := by
  change (∑ i, μ.prob i * (-Real.log (μ.atom X (X i)))) = _
  simp_rw [hc]
  rw [← sum_mul,μ.total,one_mul]

/-- Cross-entropy dominates entropy, on any finite cover of the image. -/
theorem code_bound {X : Ω → α} {s : Finset α} (hs : ∀ i, X i ∈ s)
    (q : α → ℝ) (hq : ∀ x ∈ s, 0 ≤ q x)
    (hp : ∀ x ∈ s, 0 < μ.atom X x → 0 < q x) (h : ∑ x ∈ s, q x ≤ 1) :
    μ.entropy X ≤ ∑ i, μ.prob i * (-Real.log (q (X i))) := by
  rw [μ.entropy_fiber hs,← μ.fiber hs (fun x => -Real.log (q x))]
  apply sub_nonpos.mp
  rw [← sum_sub_distrib]
  apply le_trans (b := ∑ x ∈ s, (q x - μ.atom X x))
  · apply sum_le_sum
    intro x hx
    rcases (μ.atom_nonneg X x).eq_or_lt with he|he
    · simpa [← he] using hq x hx
    have hq' := hp x hx he
    have hu := Real.log_le_sub_one_of_pos (div_pos hq' he)
    rw [Real.log_div hq'.ne' he.ne'] at hu
    have hm := mul_le_mul_of_nonneg_right hu he.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ he.ne'] at hm
    linarith only [hm]
  · rw [sum_sub_distrib,μ.atom_sum hs]
    exact sub_nonpos.mpr h

theorem entropy_le_log {X : Ω → α} {s : Finset α} (hs : ∀ i, X i ∈ s)
    (h : 0 < s.card) : μ.entropy X ≤ Real.log (s.card : ℝ) := by
  have hn : (0 : ℝ) < s.card := by exact_mod_cast h
  have hq : ∑ _x ∈ s, (s.card : ℝ)⁻¹ ≤ 1 := by
    rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hn.ne']
  have hc := μ.code_bound hs (fun _ => (s.card : ℝ)⁻¹)
    (fun _ _ => by positivity) (fun _ _ _ => by positivity) hq
  simpa only [Real.log_inv,neg_neg,← sum_mul,μ.total,one_mul] using hc

theorem subadditive (X : Ω → α) (Y : Ω → β) :
    μ.entropy (pair X Y) ≤ μ.entropy X + μ.entropy Y := by
  let S := univ.image X
  let T := univ.image Y
  have hS (i) : X i ∈ S := mem_image_of_mem X (mem_univ i)
  have hT (i) : Y i ∈ T := mem_image_of_mem Y (mem_univ i)
  have hU (i) : pair X Y i ∈ S ×ˢ T := mem_product.mpr ⟨hS i,hT i⟩
  let q := fun z : α × β => μ.atom X z.1 * μ.atom Y z.2
  have hq : ∑ z ∈ S ×ˢ T, q z ≤ 1 := by
    unfold q
    rw [sum_product,← sum_mul_sum,μ.atom_sum hS,μ.atom_sum hT,one_mul]
  have hp (z : α × β) (_ : z ∈ S ×ˢ T) (hz : 0 < μ.atom (pair X Y) z) : 0 < q z := by
    have hx := μ.mass_mono (P := fun i => pair X Y i = z) (Q := fun i => X i = z.1)
      (fun _ h => congrArg Prod.fst h)
    have hy := μ.mass_mono (P := fun i => pair X Y i = z) (Q := fun i => Y i = z.2)
      (fun _ h => congrArg Prod.snd h)
    exact mul_pos (hz.trans_le hx) (hz.trans_le hy)
  apply (μ.code_bound hU q (fun _ _ => mul_nonneg (μ.atom_nonneg _ _) (μ.atom_nonneg _ _))
    hp hq).trans
  unfold entropy
  rw [← sum_add_distrib]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rcases (μ.nonneg i).eq_or_lt with hz|hz
  · simp [← hz]
  change μ.prob i * -Real.log (μ.atom X (X i) * μ.atom Y (Y i)) =
    μ.prob i * -Real.log (μ.atom X (X i)) + μ.prob i * -Real.log (μ.atom Y (Y i))
  rw [Real.log_mul (hz.trans_le (μ.atom_ge X i)).ne' (hz.trans_le (μ.atom_ge Y i)).ne']
  ring

end Erdos52.Information.Law
