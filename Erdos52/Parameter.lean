module

public import Erdos52.Linear
public import Erdos52.Integer

/-! A row (r, a) represents value x r + 4 * a * N ≥ 0.
Its coefficient of N is nonnegative by construction. At N = 29/4 it
reduces, using x 0 = 1, to an ordinary row in the fixed proof system. -/
@[expose] public section

namespace Erdos52

abbrev ParamRow := Row × Nat

def atLimit (t : ParamRow) : Row :=
  if t.2 = 0 then t.1 else put 0 (29 * (t.2 : Int)) t.1

def Holds (x : Nat → ℝ) (N : ℝ) (t : ParamRow) : Prop :=
  0 ≤ value x t.1 + 4 * (t.2 : ℝ) * N

def OneHolds (x : Nat → ℝ) (N : ℝ) (ts : List ParamRow) : Prop :=
  ∃ t ∈ ts, Holds x N t

theorem atLimit_value {x : Nat → ℝ} (hx : x 0 = 1) (t : ParamRow) :
    value x (atLimit t) = value x t.1 + 29 * (t.2 : ℝ) := by
  unfold atLimit
  split
  · rename_i he
    simp [he]
  · rw [value_put, hx, Int.cast_mul, Int.cast_natCast]
    norm_num
    ring

theorem specialize_row {x : Nat → ℝ} {N : ℝ} (hx : x 0 = 1) (hn : N ≤ 29 / 4)
    {t : ParamRow} {r : Row} (hr : Holds x N t) (he : atLimit t = r) : Good x r := by
  subst r
  rw [Good, atLimit_value hx]
  unfold Holds at hr
  have step := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) t.2)
  linarith only [step, hr]

theorem specialize_choice {x : Nat → ℝ} {N : ℝ} (hx : x 0 = 1) (hn : N ≤ 29 / 4)
    {ts : List ParamRow} {rs : List Row}
    (ht : OneHolds x N ts) (he : ts.map atLimit = rs) : Possible x rs := by
  obtain ⟨t,hm,h⟩ := ht
  subst rs
  exact ⟨atLimit t, List.mem_map_of_mem hm, specialize_row hx hn h rfl⟩

end Erdos52
