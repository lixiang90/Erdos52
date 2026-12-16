module

public import Erdos52.Geometry.Points

/-! The lower height cutoff is chosen *after* the tuple length and
the additive constant. No uniformity in tuple length is required. -/
@[expose] public noncomputable section

namespace Erdos52.Geometry
open Finset

variable {b : ℕ}

def scale (b : ℕ) : ℝ := 2 * ((b : ℝ) - 1)^2

theorem scale_pos (hb : 2 ≤ b) : 0 < scale b := by
  have h : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  unfold scale
  have := sub_pos.mpr h
  positivity

structure Block (A : ArrayData b) (t m n : ℕ) where
  pre : Fin t → Point b
  tail : Fin m → Point b
  pre_mem : ∀ i, pre i ∈ A.row n
  tail_mem : ∀ i, tail i ∈ A.row n
  ordered : ∀ i j, height (pre i) ≤ height (tail j)

def Block.gap {A : ArrayData b} {t m n : ℕ} (u : Block A t m n) : ℝ :=
  (∑ j, height (u.tail j)) - ∑ i, height (u.pre i)

def TupleEstimate (A : ArrayData b) (t m : ℕ) : Prop :=
  ∃ C : ℝ, ∀ k : ℕ, ∃ (n : ℕ) (_ : k ≤ n) (u : Block A t m n),
    u.gap ≤ scale b * weight (support (A.row n)) + C

theorem gap_lower {A : ArrayData b} {t m n : ℕ} (u : Block A t m n) (hm : 0 < m) :
    ∃ v ∈ A.row n, ((m : ℝ) - t) * height v ≤ u.gap := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun j => height (u.tail j))
    ⟨⟨0,hm⟩, mem_univ _⟩
  have hlo := sum_le_sum hj
  have hhi := sum_le_sum (s := univ) (fun i _ => u.ordered i j)
  refine ⟨u.tail j, u.tail_mem j, ?_⟩
  rw [sub_mul]
  simpa only [Block.gap, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    using sub_le_sub hlo hhi

/-- The last quantifier switch in the proof of G. -/
theorem amplify
    (h : ∀ b : ℕ, 2 ≤ b → ∀ A : ArrayData b, ∃ t : ℕ,
      ∀ m : ℕ, 0 < m → TupleEstimate A t m) : HypothesisG := by
  by_contra hf
  obtain ⟨b,hb,L,hL,A,hA⟩ := array_of_failure hf
  obtain ⟨t,ht⟩ := h b hb A
  have hM := scale_pos hb
  obtain ⟨m,hm⟩ := exists_nat_gt ((t : ℝ) + scale b * L + 1)
  have hm0 : 0 < m := by
    have hp : (0 : ℝ) < m := lt_trans (by positivity) hm
    exact_mod_cast hp
  obtain ⟨C,hC⟩ := ht m hm0
  obtain ⟨k,hk⟩ := exists_nat_gt (scale b * L + C)
  obtain ⟨n,hkn,u,hu⟩ := hC k
  obtain ⟨v,hv,hgap⟩ := gap_lower u hm0
  have hh := A.high n v hv
  have hv0 := height_nonneg (A.valid n v hv)
  have h1 := mul_le_mul_of_nonneg_right hm.le hv0
  have h2 := mul_le_mul_of_nonneg_left (hA n v hv) hM.le
  have h3 : (k : ℝ) ≤ n := by exact_mod_cast hkn
  linarith only [h1,h2,h3,hgap,hu,hh,hk]

end Erdos52.Geometry
