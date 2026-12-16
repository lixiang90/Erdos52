module

public import Erdos52.Entropy.Condition
public import Erdos52.Entropy.Spread

/-! The query inequality at a maximum on independent restrictions. The
observed sum only has to be a function of the full output. -/
@[expose] public noncomputable section

namespace Erdos52.Information.Law
open Finset
open scoped Classical

variable {Ω Λ α β γ : Type} [Fintype Ω] [Fintype Λ] (μ : Law Ω) (ν : Law Λ)

def objective (θ : ℝ) (F : Ω → α) (G : Λ → β) (O : Ω × Λ → γ) :=
  θ * (μ.entropy F + ν.entropy G) - (μ.independent ν).entropy O

def Maximal (θ : ℝ) (F : Ω → α) (G : Λ → β) (O : Ω × Λ → γ) : Prop :=
  ∀ (X : Ω → ℤ) (Y : Λ → ℤ) (i : Ω) (j : Λ),
    (μ.given X i).objective (ν.given Y j) θ F G O ≤ μ.objective ν θ F G O

def reads {ι A B : Type} (F : ι → A) (X : ι → B) : Prop :=
  ∀ i j, F i = F j → X i = X j

theorem given_pair (X : Ω → ℤ) (Y : Λ → ℤ) {i j}
    (hi : 0 < μ.prob i) (hj : 0 < ν.prob j) :
    (μ.independent ν).given (fun w => (X w.1,Y w.2)) (i,j) =
      (μ.given X i).independent (ν.given Y j) := by
  have he {p q : Law (Ω × Λ)} (h : p.prob = q.prob) : p = q := by
    cases p; cases q; congr
  apply he
  funext w
  have hp : 0 < (μ.independent ν).prob (i,j) := mul_pos hi hj
  rw [given_prob _ hp]
  change _ / (μ.independent ν).atom _ (X i,Y j) =
    (μ.given X i).prob w.1 * (ν.given Y j).prob w.2
  rw [joint_atom,given_prob _ hi,given_prob _ hj]
  by_cases hx : X w.1 = X i <;> by_cases hy : Y w.2 = Y j <;>
    simp [hx,hy,independent, div_mul_div_comm]

theorem average_bound {θ : ℝ} {F : Ω → α} {G : Λ → β} {O : Ω × Λ → γ}
    (hm : ∀ i, 0 < μ.prob i) (hn : ∀ j, 0 < ν.prob j)
    (X : Ω → ℤ) (Y : Λ → ℤ) (k : Ω → ℝ)
    (h : ∀ i j, (μ.given X i).objective (ν.given Y j) θ F G O ≤ k i) :
    θ * (μ.cond F X + ν.cond G Y) - (μ.independent ν).cond O (fun w => (X w.1,Y w.2)) ≤
      ∑ i, μ.prob i * k i := by
  let P := μ.independent ν
  have hp (w) : 0 < P.prob w := mul_pos (hm w.1) (hn w.2)
  have hX : μ.cond F X = ∑ w : Ω × Λ, P.prob w * (μ.given X w.1).entropy F := by
    rw [μ.cond_average F X hm]
    simpa only [mul_one,ν.total] using
      (μ.product_expectation ν (fun i => (μ.given X i).entropy F) (fun _ => 1)).symm
  have hY : ν.cond G Y = ∑ w : Ω × Λ, P.prob w * (ν.given Y w.2).entropy G := by
    rw [ν.cond_average G Y hn]
    simpa only [mul_one,μ.total,one_mul] using
      (μ.product_expectation ν (fun _ => 1) (fun j => (ν.given Y j).entropy G)).symm
  rw [hX,hY,cond_average _ O _ hp,← sum_add_distrib,mul_sum,← sum_sub_distrib]
  calc
    _ ≤ ∑ w : Ω × Λ, P.prob w * k w.1 := by
      apply sum_le_sum
      rintro ⟨i,j⟩ _
      rw [given_pair _ _ X Y (hm i) (hn j)]
      apply le_trans _ (mul_le_mul_of_nonneg_left (h i j) (hp (i,j)).le)
      exact le_of_eq (by simp only [objective]; ring)
    _ = _ := by simpa only [mul_one,ν.total] using μ.product_expectation ν k (fun _ => 1)

theorem average_maximal {θ : ℝ} {F : Ω → α} {G : Λ → β} {O : Ω × Λ → γ}
    (hm : ∀ i, 0 < μ.prob i) (hn : ∀ j, 0 < ν.prob j) (h : μ.Maximal ν θ F G O)
    (X : Ω → ℤ) (Y : Λ → ℤ) :
    θ * (μ.cond F X + ν.cond G Y) - (μ.independent ν).cond O (fun w => (X w.1,Y w.2)) ≤
      μ.objective ν θ F G O := by
  simpa only [← sum_mul,μ.total,one_mul] using
    μ.average_bound ν hm hn X Y (fun _ => μ.objective ν θ F G O) (h X Y)

theorem query_of_maximal {θ : ℝ} {F : Ω → α} {G : Λ → β} {O : Ω × Λ → γ}
    (hm : ∀ i, 0 < μ.prob i) (hn : ∀ j, 0 < ν.prob j) (h : μ.Maximal ν θ F G O)
    {X : Ω → ℤ} {Y : Λ → ℤ} (hx : reads F X) (hy : reads G Y)
    (ho : reads O (plus X Y)) : μ.Query ν θ X Y := by
  have ha := μ.average_maximal ν hm hn h X Y
  rw [μ.entropy_split hx,ν.entropy_split hy] at ha
  have hz := (μ.independent ν).cond_mono O
    (X := fun w => (X w.1,Y w.2)) (Z := plus X Y)
    (fun w => mul_pos (hm w.1) (hn w.2))
    (fun _ _ he => congrArg (fun z : ℤ × ℤ => z.1 + z.2) he)
  rw [entropy_split _ ho] at hz
  unfold objective at ha
  unfold Query
  linarith only [ha,hz]

end Erdos52.Information.Law
