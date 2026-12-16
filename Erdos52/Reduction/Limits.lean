module

public import Erdos52.Parameter
public import Erdos52.Geometry.Positions

/-! Passing to exact sparse rows, including finite disjunctions whose
witness may change with the tolerance. -/
@[expose] public noncomputable section

namespace Erdos52.Reduction
open Filter Topology Geometry

abbrev Vector := ℕ → ℝ

def Loose (x : Vector) (N ε : ℝ) (r : ParamRow) : Prop :=
  0 ≤ value x r.1 + 4 * (r.2 : ℝ) * N + ε

def Choice (x : Vector) (N ε : ℝ) (rs : List ParamRow) : Prop :=
  ∃ r ∈ rs, Loose x N ε r

def Approaches (P : Vector → ℝ → Prop) : Prop :=
  ∃ M : ℝ, ∀ ε : ℝ, 0 < ε → ∃ x, (∀ i, |x i| ≤ M) ∧ P x ε

def error (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

def Limit (v : ℕ → Vector) (x : Vector) : Prop :=
  ∀ i, Tendsto (fun n => v n i) largeNat.toFilter (𝓝 (x i))

theorem extract {P : Vector → ℝ → Prop} (h : Approaches P) :
    ∃ (v : ℕ → Vector) (x : Vector), Limit v x ∧ ∀ n, P (v n) (error n) := by
  obtain ⟨M,hm⟩ := h
  choose v hv hp using fun n => hm (error n) (by unfold error; positivity)
  have hx (i) : ∃ y, Tendsto (fun n => v n i) largeNat.toFilter (𝓝 y) := by
    let U := largeNat.map (fun n => v n i)
    have hU : Set.Icc (-M) M ∈ U := by
      change ∀ᶠ n in largeNat.toFilter, v n i ∈ Set.Icc (-M) M
      exact Eventually.of_forall fun n => abs_le.mp (hv n i)
    obtain ⟨y,_,hy⟩ := isCompact_Icc.ultrafilter_le_nhds' U hU
    exact ⟨y,hy⟩
  choose x hx using hx
  exact ⟨v,x,hx,hp⟩

variable {v : ℕ → Vector} {x : Vector} {N : ℝ}

theorem eval_limit (h : Limit v x) (r : Row) :
    Tendsto (fun n => value (v n) r) largeNat.toFilter (𝓝 (value x r)) := by
  induction r with
  | nil => exact tendsto_const_nhds
  | cons p r ih =>
    rcases p with ⟨i,a⟩
    exact ((h i).const_mul (a:ℝ)).add ih

theorem close_row (h : Limit v x) {r : ParamRow}
    (he : ∀ᶠ n in largeNat.toFilter, Loose (v n) N (error n) r) : Holds x N r := by
  have h0 : Tendsto error largeNat.toFilter (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have hl := ((eval_limit h r.1).add
    (tendsto_const_nhds (x := 4 * (r.2 : ℝ) * N))).add h0
  simpa only [add_zero,Holds] using le_of_tendsto_of_tendsto
    (tendsto_const_nhds (x := (0:ℝ))) hl he

theorem close_choice (h : Limit v x) {rs : List ParamRow}
    (he : ∀ᶠ n in largeNat.toFilter, Choice (v n) N (error n) rs) : OneHolds x N rs := by
  induction rs with
  | nil =>
    obtain ⟨_,_,hm,_⟩ := he.exists
    simp at hm
  | cons r rs ih =>
    have hu : ∀ᶠ n in largeNat.toFilter, Loose (v n) N (error n) r ∨
        Choice (v n) N (error n) rs := by
      filter_upwards [he] with n hn
      obtain ⟨p,hp,hp'⟩ := hn
      rcases List.mem_cons.mp hp with rfl|hmem
      · exact Or.inl hp'
      · exact Or.inr ⟨p,hmem,hp'⟩
    rcases Ultrafilter.eventually_or.mp hu with hl|hr
    · exact ⟨r,List.mem_cons_self,close_row h hl⟩
    · obtain ⟨p,hp,hp'⟩ := ih hr
      exact ⟨p,List.mem_cons_of_mem r hp,hp'⟩

end Erdos52.Reduction
