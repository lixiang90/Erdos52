module

public import Erdos52.Entropy.Independent

/-! Real entropy bounds for the actual two independent draws used in
the contradiction argument. The estimates also work for bounded-density
reweightings on the same set, with explicit log C errors. -/
@[expose] public noncomputable section

namespace Erdos52.Information
open Finset

variable {A : Finset ℤ}

def draw (A : Finset ℤ) : A → ℤ := fun i => i.val

def uniform (A : Finset ℤ) (ha : 0 < A.card) : Law A where
  prob _ := (A.card : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    have hn : (0 : ℝ) < A.card := by exact_mod_cast ha
    rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_inv_cancel₀ hn.ne']

def output (A : Finset ℤ) (f : ℤ → ℤ → ℤ) : A × A → ℤ := fun i => f i.1 i.2

def Flat (μ : Law A) (C : ℝ) : Prop := ∀ i, μ.prob i ≤ C / A.card

/-- N is log n in units of ℓ. The bound for each two-fold image is
(2N-1)ℓ. Subtracting the entropy of one draw produces (N-1)ℓ. -/
structure Experiment (μ : Law A) (N ℓ C : ℝ) : Prop where
  input_lower : N * ℓ - Real.log C ≤ μ.entropy (draw A)
  input_upper : μ.entropy (draw A) ≤ N * ℓ
  images : ∀ f : ℤ → ℤ → ℤ, f = (· + ·) ∨ f = (· * ·) →
    let X : A × A → ℤ := fun i => i.1
    let ν := μ.independent μ
    let Z := output A f
    ν.entropy Z ≤ (2 * N - 1) * ℓ ∧
    ν.entropy Z - μ.entropy (draw A) ≤ (N - 1) * ℓ + Real.log C ∧
    ℓ - 2 * Real.log C ≤ ν.cond X Z

def Sources (N : ℝ) : Prop :=
  ∀ M : ℝ, ∃ (A : Finset ℤ) (ℓ : ℝ), Positive A ∧ 1 < A.card ∧
    M < ℓ ∧ 0 < ℓ ∧ Real.log (A.card : ℝ) = N * ℓ ∧
    (∃ μ : Law A, Experiment μ N ℓ 1) ∧
    ∀ (μ : Law A) (C : ℝ), 1 ≤ C → Flat μ C → Experiment μ N ℓ C

theorem paired_entropy (ha : Positive A) (μ : Law A) (f : ℤ → ℤ → ℤ)
    (hf : f = (· + ·) ∨ f = (· * ·)) :
    (μ.independent μ).entropy (pair (fun i : A × A => (i.1 : ℤ)) (output A f)) =
      μ.entropy (draw A) + μ.entropy (draw A) := by
  rw [← μ.joint_entropy μ (draw A) (draw A)]
  apply Law.entropy_congr
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp only [pair,output,draw,Prod.mk.injEq]
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨h,?_⟩
    rw [h] at h'
    rcases hf with rfl|rfl
    · exact add_left_cancel h'
    · exact mul_left_cancel₀ (ha k k.property).ne' h'
  · rintro ⟨h,h'⟩
    exact ⟨h,by rw [h,h']⟩

theorem experiment_of_growth {x : ℝ} (hx : 0 < x) (ha : Positive A) (hn : 0 < A.card)
    (hg : growth A ≤ (A.card : ℝ) ^ (2-x))
    (μ : Law A) (C : ℝ) (hc : 1 ≤ C) (hμ : Flat μ C) :
    Experiment μ (1/x) (x * Real.log (A.card : ℝ)) C := by
  have hp : (0 : ℝ) < A.card := by exact_mod_cast hn
  have he : 1/x * (x * Real.log (A.card : ℝ)) = Real.log (A.card : ℝ) := by
    rw [← mul_assoc,div_mul_cancel₀ _ hx.ne',one_mul]
  have hlo : 1/x * (x * Real.log (A.card : ℝ)) - Real.log C ≤ μ.entropy (draw A) := by
    have h := μ.entropy_lower (X := draw A) (c := C / A.card) (fun i => by
      rw [μ.atom_of_injective (X := draw A) (fun _ _ h => Subtype.ext h)]
      exact hμ i)
    rw [Real.log_div (by linarith : C ≠ 0) hp.ne'] at h
    linarith
  refine ⟨hlo,?_,?_⟩
  · rw [he]
    exact μ.entropy_le_log (X := draw A) (s := A) (fun i => i.property) hn
  intro f hf X ν Z
  have hmem (i : A × A) : Z i ∈ image₂ f A A :=
    mem_image₂.mpr ⟨_,i.1.property,_,i.2.property,rfl⟩
  obtain ⟨a,ha'⟩ := card_pos.mp hn
  have hcard : 0 < (image₂ f A A).card :=
    card_pos.mpr ⟨_,hmem (⟨a,ha'⟩,⟨a,ha'⟩)⟩
  have hu : ((image₂ f A A).card : ℝ) ≤ growth A := by
    rcases hf with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hz := (ν.entropy_le_log hmem hcard).trans
    (Real.log_le_log (by exact_mod_cast hcard) (hu.trans hg))
  rw [Real.log_rpow hp] at hz
  have hj : ν.entropy (pair X Z) = μ.entropy (draw A) + μ.entropy (draw A) :=
    paired_entropy ha μ f hf
  refine ⟨by linarith only [hz,he],by linarith only [hz,he,hlo],?_⟩
  unfold Law.cond
  linarith only [hz,he,hlo,hj]

theorem sources_of_examples {x : ℝ} (hx : 0 < x) (ex : LargeExamples x) :
    Sources (1/x) := by
  intro M
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp (M/x))
  obtain ⟨A,ha,hn,hg⟩ := ex (m+2)
  have hn1 : 1 < A.card := by omega
  have hp : (1 : ℝ) < A.card := by exact_mod_cast hn1
  have hl : M/x < Real.log (A.card : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith : (0:ℝ) < A.card)]
    exact hm.trans_le (by exact_mod_cast (show m ≤ A.card by omega))
  have h := experiment_of_growth hx ha (by omega) hg
  refine ⟨A,_,ha,hn1,?_,mul_pos hx (Real.log_pos hp),?_,⟨uniform A (by omega),?_⟩,h⟩
  · rw [mul_comm]
    exact (div_lt_iff₀ hx).mp hl
  · rw [← mul_assoc,div_mul_cancel₀ _ hx.ne',one_mul]
  · apply h _ _ le_rfl
    intro i
    simp [uniform]

end Erdos52.Information
