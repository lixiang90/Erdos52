module

public import Erdos52.Entropy.Misses
public import Erdos52.Entropy.Relations

/-! The no-large-atom lemma for an integer homomorphism at a maximum.
The constant depends on θ alone, even as the two alphabets vary. -/
@[expose] public noncomputable section

namespace Erdos52.Information.Law
open Finset
variable {Ω Λ : Type} [Fintype Ω] [Fintype Λ] (μ : Law Ω) (ν : Law Λ)

theorem entropy_of_no_mode (Y : Λ → ℤ) (hn : ∀ j, 0 < ν.prob j)
    {s : ℝ} (h : ∀ b, s < ν.miss Y b) : s ≤ ν.entropy Y := by
  calc
    s = ∑ j, ν.prob j * s := by rw [← sum_mul,ν.total,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (ν.nonneg _)
      have hp := (hn j).trans_le (ν.atom_ge Y j)
      change s ≤ -Real.log (ν.atom Y (Y j))
      have hh := h (Y j)
      unfold miss at hh
      linarith only [hh, Real.log_le_sub_one_of_pos hp]

def Query (θ : ℝ) (X : Ω → ℤ) (Y : Λ → ℤ) : Prop :=
  (μ.independent ν).entropy (plus X Y) ≤ θ * (μ.entropy X + ν.entropy Y)

theorem no_large_atom (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
    ∀ {Ω Λ : Type} [Fintype Ω] [Fintype Λ] (μ : Law Ω) (ν : Law Λ),
    (∀ i, 0 < μ.prob i) → (∀ j, 0 < ν.prob j) →
    ∀ (X : Ω → ℤ) (Y : Λ → ℤ), μ.Query ν θ X Y →
    ∀ a, (∃ i, X i ≠ a) → μ.atom X a ≤ 1 - α := by
  let r := (1-θ)/4
  have hr : 0 < r := by unfold r; linarith
  have hr' : r < 1 := by unfold r; linarith
  let K := 2/r
  have hK : 0 < K := by unfold K; positivity
  let s := min r (Real.exp (-K))
  have hs : 0 < s := lt_min hr (Real.exp_pos _)
  have hs' : s ≤ r := min_le_left _ _
  have hsK : s ≤ Real.exp (-K) := min_le_right _ _
  let d := r*s
  have hd : 0 < d := mul_pos hr hs
  have hd1 : d ≤ 1 := (mul_le_of_le_one_right hr.le (hs'.trans hr'.le)).trans hr'.le
  have hl : 0 < 1 - Real.log d := by linarith [Real.log_nonpos hd.le hd1]
  let α := min s (d / (1 - Real.log d))
  have ha : 0 < α := lt_min hs (div_pos hd hl)
  have has : α ≤ s := min_le_left _ _
  refine ⟨α,ha,has.trans (hs'.trans hr'.le),?_⟩
  intro Ω Λ _ _ μ ν hm hn X Y hq a hna
  by_contra! hh
  let u := μ.miss X a
  have hu0 : 0 < u := by
    obtain ⟨i,hi⟩ := hna
    exact ((hm i).trans_le (μ.atom_ge X i)).trans_le
      (le_sub_iff_add_le.mpr (μ.atom_add_le hi))
  have hua : u ≤ α := by unfold u miss; linarith only [hh]
  have hus := hua.trans has
  have hur := hus.trans hs'
  have hX := μ.entropy_from_miss X a (hus.trans hsK)
  have hXp := (mul_pos hu0 hK).trans_le hX
  have hY0 := ν.entropy_nonneg Y
  have hSum := add_pos_of_pos_of_nonneg hXp hY0
  have hru := mul_le_mul_of_nonneg_right hur hY0
  have hcontr : θ * (μ.entropy X + ν.entropy Y) +
      3 * r * (μ.entropy X + ν.entropy Y) < μ.entropy X + ν.entropy Y := by
    rw [← add_mul]
    exact mul_lt_of_lt_one_left hSum (by unfold r; linarith)
  unfold Query at hq
  by_cases hv : ∃ b, ν.miss Y b ≤ s
  · obtain ⟨b,hb⟩ := hv
    have hY := ν.entropy_from_miss Y b (hb.trans hsK)
    have aux (w H : ℝ) (hw : w * K ≤ H) : w * 2 ≤ r * H := by
      unfold K at hw
      rw [← mul_div_assoc] at hw
      rw [mul_comm r]
      exact (div_le_iff₀ hr).mp hw
    have hx := aux u _ hX
    have hy := aux _ _ hY
    have hrv := mul_le_mul_of_nonneg_left (hb.trans hs') hXp.le
    have hc := μ.two_misses ν X Y a b hm hn
    have hlog : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hlu := mul_le_mul_of_nonneg_left hlog hu0.le
    have hlv := mul_le_mul_of_nonneg_left hlog (ν.miss_nonneg Y b)
    have hrr := mul_nonneg hr.le hSum.le
    have hv0 := ν.miss_nonneg Y b
    unfold u at *
    linarith only [hx,hy,hru,hrv,hc,hq,hcontr,hlu,hlv,hrr,hv0]
  · push Not at hv
    have hY := ν.entropy_of_no_mode Y hn hv
    have hrY : d ≤ r * ν.entropy Y := mul_le_mul_of_nonneg_left hY hr.le
    have hrX := mul_nonneg hr.le hXp.le
    have hcost : u * (1 - Real.log d) ≤ d :=
      (le_div_iff₀ hl).mp (hua.trans (min_le_right _ _))
    have hc := μ.one_miss ν X Y a hn d hd
    unfold u at *
    linarith only [hcost,hc,hru,hrY,hrX,hq,hcontr,hu0]

end Erdos52.Information.Law
