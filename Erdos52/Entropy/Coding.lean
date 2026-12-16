module

public import Erdos52.Entropy.Independent

/-! A finite coding bound with an additive allowance for excess mass.
It will be used to compare a sum against its two independent inputs. -/
@[expose] public noncomputable section

namespace Erdos52.Information.Law
open Finset
open scoped Classical
variable {Ω Λ α : Type} [Fintype Ω] [Fintype Λ] (μ : Law Ω) (ν : Law Λ)

theorem atom_le (X : Ω → α) (x : α) : μ.atom X x ≤ 1 := by
  have := μ.mass_compl (fun i => X i = x)
  exact (le_add_of_nonneg_right (μ.mass_nonneg _)).trans this.le

theorem cost_nonneg (X : Ω → α) (x : α) : 0 ≤ -Real.log (μ.atom X x) :=
  neg_nonneg.mpr (Real.log_nonpos (μ.atom_nonneg _ _) (μ.atom_le _ _))

theorem entropy_nonneg (X : Ω → α) : 0 ≤ μ.entropy X :=
  sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) (μ.cost_nonneg X _)

theorem mass_atom_sum (X : Ω → α) (s : Finset α) : ∑ x ∈ s, μ.atom X x ≤ 1 := by
  rw [← μ.atom_sum (X := X) (s := s ∪ univ.image X)
    (fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ i)))]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => μ.atom_nonneg _ _)

theorem atom_add_le {X : Ω → α} {x y} (hne : x ≠ y) :
    μ.atom X x + μ.atom X y ≤ 1 := by
  simpa [hne] using μ.mass_atom_sum X {x,y}

def miss (X : Ω → α) (a : α) := 1 - μ.atom X a

theorem miss_nonneg (X : Ω → α) (a : α) : 0 ≤ μ.miss X a :=
  sub_nonneg.mpr (μ.atom_le X a)

theorem miss_sum [DecidableEq α] (X : Ω → α) (a : α) :
    ∑ i, μ.prob i * (if X i = a then (0:ℝ) else 1) = μ.miss X a := by
  have h := μ.mass_compl (fun i => X i = a)
  unfold miss atom
  rw [← eq_sub_iff_add_eq'.mpr h]
  unfold mass
  apply sum_congr rfl
  intro i _
  by_cases hi : X i = a <;> simp [hi]

theorem entropy_from_miss (X : Ω → α) (a : α) {K : ℝ}
    (h : μ.miss X a ≤ Real.exp (-K)) :
    μ.miss X a * K ≤ μ.entropy X := by
  rw [← μ.miss_sum X a,sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_assoc]
  rcases (μ.nonneg i).eq_or_lt with hi|hi
  · simp [← hi]
  apply mul_le_mul_of_nonneg_left _ hi.le
  by_cases he : X i = a
  · rw [ite_eq_left he,zero_mul]
    exact μ.cost_nonneg _ _
  rw [ite_eq_right he,one_mul]
  have hp := hi.trans_le (μ.atom_ge X i)
  have h1 : μ.atom X (X i) ≤ μ.miss X a := le_sub_iff_add_le.mpr (μ.atom_add_le he)
  have h2 := (Real.log_le_iff_le_exp hp).mpr (h1.trans h)
  exact le_neg.mpr h2

/-- An ordinary loss bound with unnormalised codeweights. The allowance
is linear in the excess mass, since log t ≤ t − 1. -/
theorem excess {X : Ω → α} {s : Finset α} (hs : ∀ i, X i ∈ s)
    (q : α → ℝ) (hq : ∀ x ∈ s, 0 ≤ q x)
    (hp : ∀ x ∈ s, 0 < μ.atom X x → 0 < q x) (δ : ℝ) (h : ∑ x ∈ s, q x ≤ 1 + δ) :
    μ.entropy X ≤ (∑ i, μ.prob i * (-Real.log (q (X i)))) + δ := by
  rw [μ.entropy_fiber hs,← μ.fiber hs (fun x => -Real.log (q x)),add_comm _ δ,
    ← sub_le_iff_le_add,← sum_sub_distrib]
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
    linarith only [h]

def plus (X : Ω → ℤ) (Y : Λ → ℤ) (i : Ω × Λ) := X i.1 + Y i.2

def sumProb (X : Ω → ℤ) (Y : Λ → ℤ) := (μ.independent ν).atom (plus X Y)

theorem translate_le (X : Ω → ℤ) (Y : Λ → ℤ) (s : Finset ℤ) (a : ℤ) :
    ∑ y ∈ s, μ.sumProb ν X Y (a+y) ≤ 1 := by
  have h := (μ.independent ν).mass_atom_sum (plus X Y) (s.image (fun y => a+y))
  rw [sum_image (fun _ _ _ _ he => add_left_cancel he)] at h
  exact h

theorem product_expectation (f : Ω → ℝ) (g : Λ → ℝ) :
    ∑ i : Ω × Λ, (μ.independent ν).prob i * (f i.1 * g i.2) =
      (∑ i, μ.prob i * f i) * (∑ j, ν.prob j * g j) := by
  rw [Fintype.sum_prod_type,sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [independent]; ring

/-- Charge the extra lengths K after revealing the sum. -/
theorem sum_coding (X : Ω → ℤ) (Y : Λ → ℤ)
    (K : ℤ → ℤ → ℝ) (δ : ℝ)
    (h : ∑ x ∈ univ.image X, ∑ y ∈ univ.image Y,
      μ.sumProb ν X Y (x+y) * Real.exp (-K x y) ≤ 1 + δ) :
    μ.entropy X + ν.entropy Y ≤ (μ.independent ν).entropy (plus X Y) +
      (∑ i : Ω × Λ, (μ.independent ν).prob i * K (X i.1) (Y i.2)) + δ := by
  let W := μ.independent ν
  let R := μ.sumProb ν X Y
  let U (i : Ω × Λ) := (X i.1,Y i.2)
  let S := univ.image X ×ˢ univ.image Y
  let q (z : ℤ × ℤ) := R (z.1 + z.2) * Real.exp (-K z.1 z.2)
  have hs (i) : U i ∈ S := mem_product.mpr
    ⟨mem_image_of_mem X (mem_univ _),mem_image_of_mem Y (mem_univ _)⟩
  have hq (z) (_ : z ∈ S) : 0 ≤ q z :=
    mul_nonneg (W.atom_nonneg (plus X Y) _) (Real.exp_pos _).le
  have hp (z) (_ : z ∈ S) (hz : 0 < W.atom U z) : 0 < q z := by
    apply mul_pos _ (Real.exp_pos _)
    exact hz.trans_le (W.mass_mono (P := fun i => U i = z)
      (Q := fun i => plus X Y i = z.1 + z.2) (fun _ he => congrArg (fun u => u.1 + u.2) he))
  have hb : ∑ z ∈ S, q z ≤ 1 + δ := by rw [sum_product]; exact h
  rw [← joint_entropy]
  apply (W.excess hs q hq hp δ hb).trans
  apply le_of_eq
  unfold entropy
  rw [← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rcases (W.nonneg i).eq_or_lt with hi|hi
  · change W.prob i * _ = W.prob i * _ + W.prob i * _
    simp [← hi]
  have hz : 0 < R (plus X Y i) := hi.trans_le (W.atom_ge _ _)
  change W.prob i * (-Real.log (R (plus X Y i) * Real.exp (-K (X i.1) (Y i.2)))) =
    W.prob i * (-Real.log (R (plus X Y i))) + W.prob i * K (X i.1) (Y i.2)
  rw [Real.log_mul hz.ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

end Erdos52.Information.Law
