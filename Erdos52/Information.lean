module

public import Erdos52.Integer

/-! A pointwise version of the identity in Section 7.2. The extra term
on the left accounts for dependence. No independence or approximation is
assumed. Use any conditional distribution as the finite weight function. -/
@[expose] public section

namespace Erdos52.Information

variable {Ω α β γ : Type} [Fintype Ω]

def pair (X : Ω → α) (Y : Ω → β) : Ω → α × β := fun i => (X i, Y i)

noncomputable def length (μ : Ω → ℝ) (ω : Ω) (X : Ω → α) : ℝ := by
  classical
  exact -Real.log (∑ i : Ω, if X i = X ω then μ i else 0)

noncomputable def info (μ : Ω → ℝ) (ω : Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  length μ ω X + length μ ω Y - length μ ω (pair X Y)

noncomputable def givenInfo (μ : Ω → ℝ) (ω : Ω) (X : Ω → α) (Y : Ω → β) (C : Ω → γ) : ℝ :=
  length μ ω (pair X C) + length μ ω (pair Y C) -
    length μ ω (pair (pair X Y) C) - length μ ω C

theorem length_eq {μ : Ω → ℝ} {ω : Ω} {X : Ω → α} {Y : Ω → β}
    (h : ∀ i, X i = X ω ↔ Y i = Y ω) : length μ ω X = length μ ω Y := by
  unfold length
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : X i = X ω
  · simp [hi, (h i).mp hi]
  · simp [hi, mt (h i).mpr hi]

/-- T = D + W + Q = S + M. The two observations Q and M use the same B.
For a probability law and a sample of positive mass these are ordinary
information densities. -/
theorem shared_noise (μ : Ω → ℝ) (ω : Ω) (D Z B W : Ω → ℚ) :
    let S := D + Z
    let Q := Z + B
    let M := W + B
    let L := D + W
    let T := L + Q
    info μ ω Q S + givenInfo μ ω W (pair Z B) D =
      givenInfo μ ω Z T D + info μ ω D T - info μ ω D L - givenInfo μ ω D M S +
      info μ ω Q L + givenInfo μ ω Q S T + givenInfo μ ω D M (pair Q S) := by
  intro S Q M L T
  have h₁ : length μ ω (pair Z D) = length μ ω (pair D S) := by
    apply length_eq
    intro i
    simp only [pair, S, Pi.add_apply, Prod.mk.injEq]
    grind
  have h₂ : length μ ω (pair T D) = length μ ω (pair D T) := by
    apply length_eq
    intro i
    simp only [pair, Prod.mk.injEq, and_comm]
  have h₃ : length μ ω (pair (pair Z T) D) = length μ ω (pair (pair D M) S) := by
    apply length_eq
    intro i
    simp only [pair, S, M, T, L, Q, Pi.add_apply, Prod.mk.injEq]
    grind
  have h₄ : length μ ω (pair M S) = length μ ω (pair S T) := by
    apply length_eq
    intro i
    simp only [pair, S, M, T, L, Q, Pi.add_apply, Prod.mk.injEq]
    grind
  have h₅ : length μ ω (pair Q L) = length μ ω (pair Q T) := by
    apply length_eq
    intro i
    simp only [pair, T, Pi.add_apply, Prod.mk.injEq]
    grind
  have h₆ : length μ ω (pair M (pair Q S)) = length μ ω (pair (pair Q S) T) := by
    apply length_eq
    intro i
    simp only [pair, S, M, T, L, Q, Pi.add_apply, Prod.mk.injEq]
    grind
  have h₇ : length μ ω (pair W D) = length μ ω (pair D L) := by
    apply length_eq
    intro i
    simp only [pair, L, Pi.add_apply, Prod.mk.injEq]
    grind
  have h₈ : length μ ω (pair (pair Z B) D) = length μ ω (pair D (pair Q S)) := by
    apply length_eq
    intro i
    simp only [pair, Q, S, Pi.add_apply, Prod.mk.injEq]
    grind
  have h₉ : length μ ω (pair (pair W (pair Z B)) D) =
      length μ ω (pair (pair D M) (pair Q S)) := by
    apply length_eq
    intro i
    simp only [pair, Q, S, M, Pi.add_apply, Prod.mk.injEq]
    grind
  unfold info givenInfo
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]
  ring

end Erdos52.Information
