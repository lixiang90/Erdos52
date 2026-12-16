module

public import Erdos52.Entropy.Restrict

/-! A restriction of the first input to mass at least γ costs at most
log 2 / γ at a maximum. We only need upper bounds on the two fibers. -/
@[expose] public noncomputable section
namespace Erdos52.Information.Law
open Finset
open scoped Classical
variable {Ω Λ α β δ : Type} [Fintype Ω] [Fintype Λ] (μ : Law Ω) (ν : Law Λ)

def mark (P : Ω → Prop) (i : Ω) : ℤ := if P i then 1 else 0

omit [Fintype Ω] in
theorem mark_eq {P : Ω → Prop} {i j} (h : mark P i = mark P j) (hj : P j) : P i := by
  by_contra hi
  simp [mark,hi,hj] at h

theorem charge {θ γ U : ℝ} {F : Ω → α} {G : Λ → β} {O : Ω × Λ → δ}
    (hm : ∀ i, 0 < μ.prob i) (hn : ∀ j, 0 < ν.prob j)
    (hθ : 0 < θ) (ht : θ < 1) (hg : 0 < γ)
    (h : μ.Maximal ν θ F G O) (P : Ω → Prop) (hp : γ ≤ μ.mass P)
    (hu : ∀ i, P i → (μ.given (mark P) i).objective ν θ F G O ≤ U - Real.log 2 / γ) :
    μ.objective ν θ F G O ≤ U := by
  let X := mark P
  let Y : Λ → ℤ := fun _ => 0
  let D := Real.log 2 / γ
  let A := μ.objective ν θ F G O
  let k := fun i => A + (if P i then 1 else 0) * (U - D - A)
  have hy (j) : ν.given Y j = ν := ν.given_constant (hn j) (fun _ => rfl)
  have hk (i j) : (μ.given X i).objective (ν.given Y j) θ F G O ≤ k i := by
    rw [hy]
    by_cases hi : P i
    · simpa [k,hi,X,D] using hu i hi
    · have hb := h X Y i j
      rw [hy] at hb
      simpa [k,hi,A] using hb
  have hc := μ.average_bound ν hm hn X Y k hk
  have he : ∑ i, μ.prob i * k i = A + μ.mass P * (U-D-A) := by
    unfold k mass
    simp_rw [mul_add,← mul_assoc,sum_add_distrib,← sum_mul]
    simp [μ.total]
  rw [he] at hc
  have hY : ν.cond G Y = ν.entropy G := by
    rw [ν.cond_average G Y hn]
    simp_rw [hy]
    rw [← sum_mul,ν.total,one_mul]
  rw [hY] at hc
  have hx : μ.entropy X ≤ Real.log 2 := by
    have hx (i) : X i ∈ ({0,1} : Finset ℤ) := by
      by_cases hi : P i <;> simp [X,mark,hi]
    simpa using μ.entropy_le_log hx (by decide)
  have hX : μ.entropy F - Real.log 2 ≤ μ.cond F X := by
    have hle := μ.entropy_right (X := pair F X) (Y := F)
      (fun _ _ he => congrArg Prod.fst he)
    unfold cond
    linarith only [hx,hle]
  have hO : (μ.independent ν).cond O (fun w => (X w.1,Y w.2)) ≤ (μ.independent ν).entropy O :=
    sub_le_iff_le_add.mpr (subadditive _ _ _)
  have hA : A ≤ Real.log 2 + (A + μ.mass P * (U-D-A)) := by
    have ht' := mul_le_mul_of_nonneg_right ht.le (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    have h0 := mul_le_mul_of_nonneg_left hX hθ.le
    have hdef : A = θ * (μ.entropy F + ν.entropy G) - (μ.independent ν).entropy O := rfl
    linarith only [hc,hdef,h0,ht',hO]
  have hd : Real.log 2 ≤ μ.mass P * D := by
    have hD : 0 ≤ D := div_nonneg (Real.log_nonneg (by norm_num)) hg.le
    have h0 := mul_le_mul_of_nonneg_right hp hD
    unfold D at *
    rwa [mul_div_cancel₀ _ hg.ne'] at h0
  by_contra! ha
  have hs := mul_lt_mul_of_pos_left (show U < A from ha) (hg.trans_le hp)
  linarith only [hA,hd,hs]

end Erdos52.Information.Law
