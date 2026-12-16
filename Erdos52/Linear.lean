module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Cast
public import Mathlib.Tactic.Ring

/-!
Sparse linear certificates. Coordinates are natural numbers. Coordinate 0
is constrained to evaluate to one. No ordered-field decision procedure is
used to validate the multipliers.
-/
@[expose] public section

namespace Erdos52

abbrev Row := List (Nat × Int)

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def value (x : Nat → K) : Row → K
  | [] => 0
  | (i,c) :: r => (c : K) * x i + value x r

def put (i : Nat) (c : Int) : Row → Row
  | [] => if c == 0 then [] else [(i,c)]
  | (j,d) :: r =>
    if i < j then (i,c) :: (j,d) :: r
    else if i == j then
      if c+d == 0 then r else (i,c+d) :: r
    else (j,d) :: put i c r

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem value_put (x : Nat → K) (i : Nat) (c : Int) (r : Row) :
    value x (put i c r) = (c : K) * x i + value x r := by
  induction r with
  | nil =>
    by_cases h : c = 0 <;> simp [put, h, value]
  | cons p r ih =>
    rcases p with ⟨j,d⟩
    simp only [put, beq_iff_eq]
    split
    · rfl
    split
    · subst j
      split
      · rename_i he
        rw [value, ← add_assoc, ← add_mul, ← Int.cast_add, he]
        simp
      · simp only [value, Int.cast_add]
        ring
    · rw [value, ih, value]
      ring

def axpy (a : Int) : Row → Row → Row
  | [], r => r
  | (i,c) :: u, r => put i (a*c) (axpy a u r)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem value_axpy (x : Nat → K) (a : Int) (u r : Row) :
    value x (axpy a u r) = (a : K) * value x u + value x r := by
  induction u with
  | nil => simp [value, axpy]
  | cons p u ih =>
    rcases p with ⟨i,c⟩
    rw [axpy, value_put, ih, value, Int.cast_mul]
    ring

def combine : List (Nat × Row) → Row
  | [] => []
  | (w,r) :: t => axpy w r (combine t)

def Good (x : Nat → K) (r : Row) : Prop := 0 ≤ value x r

def Possible (x : Nat → K) (rows : List Row) : Prop :=
  ∃ r ∈ rows, Good x r

def AllGood (x : Nat → K) : List (Nat × Row) → Prop
  | [] => True
  | (_,r) :: t => Good x r ∧ AllGood x t

theorem combine_good (x : Nat → K) (l : List (Nat × Row)) (h : AllGood x l) :
    Good x (combine l) := by
  induction l with
  | nil => simp [Good, combine, value]
  | cons p l ih =>
    rcases p with ⟨w,r⟩
    rw [AllGood] at h
    rw [Good, combine, value_axpy, Int.cast_natCast]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) h.1) (ih h.2)

def negativeConstant : Row → Bool
  | [] => false
  | _ :: _ :: _ => false
  | [(i,c)] => decide (i = 0 ∧ c < 0)

theorem negative_sound (x : Nat → K) (hx : x 0 = 1) (r : Row)
    (h : negativeConstant r = true) : value x r < 0 := by
  match r with
  | [] | _ :: _ :: _ => simp [negativeConstant] at h
  | [(i,c)] =>
    simp only [negativeConstant, decide_eq_true_eq] at h
    rcases h with ⟨rfl, hc⟩
    simp only [value, hx, mul_one, add_zero]
    exact Int.cast_lt_zero.mpr hc

theorem refute {x : Nat → K} (hx : x 0 = 1) (l : List (Nat × Row))
    (hs : AllGood x l) (h : negativeConstant (combine l) = true) : False :=
  (not_lt_of_ge (combine_good x l hs)) (negative_sound x hx _ h)

theorem transport {x : Nat → K} {u v : Row} (r : Row) (a b : Nat)
    (hb : 0 < b) (h : value x v ≤ value x u)
    (e : axpy a u (axpy (- (a : Int)) v (axpy (- (b : Int)) r [])) = []) :
    Good x r := by
  have t := congrArg (value x) e
  simp only [value_axpy, value, Int.cast_neg, Int.cast_natCast] at t
  have eq : (b : K) * value x r = a * (value x u - value x v) := by
    calc
      _ = b * value x r + 0 := (add_zero _).symm
      _ = _ := by rw [← t]; ring
  exact nonneg_of_mul_nonneg_right
    (eq.symm ▸ mul_nonneg (Nat.cast_nonneg a) (sub_nonneg.mpr h)) (Nat.cast_pos.mpr hb)

omit [IsStrictOrderedRing K] in
theorem winner {x : Nat → K} {rs : List Row} (h : Possible x rs) :
    ∃ u ∈ rs, Good x u ∧ ∀ v ∈ rs, value x v ≤ value x u := by
  induction rs with
  | nil => simp [Possible] at h
  | cons a rs ih =>
    by_cases hv : ∀ v ∈ rs, value x v ≤ value x a
    · obtain ⟨u,hm,hg⟩ := h
      have ha : Good x a := by
        rcases List.mem_cons.mp hm with h'|h'
        · exact h' ▸ hg
        · exact le_trans hg (hv u h')
      refine ⟨a, List.mem_cons_self, ha, ?_⟩
      intro v hm
      rcases List.mem_cons.mp hm with rfl|hm
      · exact le_rfl
      · exact hv v hm
    · obtain ⟨v,hm,hl⟩ : ∃ v ∈ rs, value x a < value x v := by
        simpa only [not_forall, not_le, exists_prop] using hv
      have hp : Possible x rs := by
        obtain ⟨w,hw,hg⟩ := h
        rcases List.mem_cons.mp hw with rfl|hw
        · exact ⟨v,hm,le_trans hg hl.le⟩
        · exact ⟨w,hw,hg⟩
      obtain ⟨u,hu,gu,mu⟩ := ih hp
      refine ⟨u,List.mem_cons_of_mem _ hu,gu,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact hl.le.trans (mu v hm)
      · exact mu w hw
end Erdos52
