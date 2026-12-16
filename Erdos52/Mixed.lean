module

public import Erdos52.Integer

/-! The scalar summation at the opposite endpoint. The two terminal
observations have the same coefficient, even for a list of length two. -/
@[expose] public section

namespace Erdos52

open Finset

/-- The accumulated ambiguity of a raw prefix. K may be negative. -/
theorem raw_prefix (E K : ℝ) (he : 0 ≤ E) (l : ℕ) :
    (∑ j ∈ range l, min E (max 0 (((j : ℝ) + 1) * E - K))) =
    max 0 ((l : ℝ) * E - K) - max 0 (-K) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    have ht : max 0 ((l : ℝ) * E - K) +
        min E (max 0 (((l : ℝ) + 1) * E - K)) =
        max 0 (((l : ℝ) + 1) * E - K) := by
      by_cases h : 0 ≤ (l : ℝ) * E - K
      · have hp : E ≤ ((l : ℝ) + 1) * E - K := by linarith
        rw [max_eq_right h, max_eq_right (he.trans hp), min_eq_left hp]
        ring
      · have hp : max 0 (((l : ℝ) + 1) * E - K) ≤ E :=
          max_le he (by linarith)
        rw [max_eq_left (le_of_not_ge h), min_eq_right hp, zero_add]
    linarith only [ht]

theorem prefix_count (w : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range n, ∑ i ∈ range (j + 1), w i) =
    ∑ i ∈ range n, ((n : ℝ) - i) * w i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_range_succ, ← add_assoc,
      ← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro i _
      push_cast
      ring
    · push_cast
      ring

/-- Here m = n+2. The first n observations appear in the prefix sum,
and all m observations are charged twice at the endpoint. -/
theorem double_terminal (w : ℕ → ℝ) (n : ℕ) :
    2 * (∑ i ∈ range (n+2), w i) + (∑ j ∈ range n, ∑ i ∈ range (j+1), w i) =
    (∑ i ∈ range (n+1), ((n : ℝ) + 2 - i) * w i) + 2 * w (n+1) := by
  rw [prefix_count, sum_range_succ, sum_range_succ, sum_range_succ, mul_add, mul_add]
  rw [add_right_comm _ (2 * w (n+1)), add_right_comm _ (2 * w n), mul_sum,
    ← sum_add_distrib]
  congr 2
  · apply sum_congr rfl
    intro i _
    ring
  · ring

/-- The mixed-layer comparison, starting from the summed information
inequality. F and w list the requirements and costs at the chosen layers.
The hypothesis permits a separate maximizing layer at each position. -/
theorem mixed_layers (n l : ℕ) (F w ψ : ℕ → ℝ) (g U B χ : ℝ)
    (hs : (∑ i ∈ range (n+2), F i) ≤
      U - g - l * B + ((n : ℝ) + 2) * g + χ +
      2 * (((l : ℝ) + 1) * g + ∑ i ∈ range (n+2), w i) +
      (((l : ℝ)+1)*(l+2)/2 + n*(l+1)) * g +
      ∑ j ∈ range n, ∑ i ∈ range (j+1), w i)
    (hm : ∀ i ∈ range (n+1), ψ (n+1-i) ≤ F i - 2*g - ((n : ℝ)+2-i)*w i)
    (ht : ψ 1 ≤ F (n+1) - 2*g - 2*w (n+1)) :
    ψ 1 + (∑ i ∈ range (n+1), ψ (n+1-i)) ≤
      U + (((n : ℝ)+2)*l + ((l : ℝ)+1)*(l+2)/2 - 1)*g - l*B + χ := by
  have h := sum_le_sum hm
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at h
  have hw := double_terminal w n
  rw [sum_range_succ] at hs
  push_cast at h
  linarith only [hs, h, ht, hw]

end Erdos52
