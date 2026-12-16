module

public import Erdos52.Entropy.Events

/-! Absorption of the information in a long sum, Section 3.2. The
finite inequality keeps the exact joint noise entropy. The analytic
limit lemma requires monotone pure increments and noise offsets. -/
@[expose] public noncomputable section
namespace Erdos52.Information
open Finset Filter Topology
open scoped Classical

namespace Law
variable {Ω α β γ δ E : Type} [Fintype Ω] (μ : Law Ω)

theorem cond_congr {Y : Ω → β} {X : Ω → α} {Z : Ω → γ} {W : Ω → δ}
    (h : ∀ i j, X i = X j ↔ W i = W j)
    (h' : ∀ i j, X i = X j → (Y i = Y j ↔ Z i = Z j)) :
    μ.cond Y X = μ.cond Z W := by
  unfold cond
  rw [μ.entropy_congr h]
  congr 1
  apply entropy_congr
  intro i j
  simp only [pair,Prod.mk.injEq,← h i j]
  exact and_congr_left (h' i j)

theorem chain (Y : Ω → β) (X : Ω → α) (R : Ω → γ) :
    μ.cond Y (pair X R) = μ.cond (pair Y X) R - μ.cond X R := by
  have he : μ.entropy (pair Y (pair X R)) = μ.entropy (pair (pair Y X) R) := by
    apply entropy_congr
    intro i j
    simp [pair,and_assoc]
  unfold cond
  rw [he]
  ring

theorem swap_info (Y : Ω → β) (X : Ω → α) (R : Ω → γ) :
    μ.cond Y R - μ.cond Y (pair X R) = μ.cond X R - μ.cond X (pair Y R) := by
  have he : μ.cond (pair Y X) R = μ.cond (pair X Y) R := by
    apply cond_congr _ (fun _ _ => Iff.rfl)
    intro i j _
    simp [pair,and_comm]
  rw [μ.chain Y X R,μ.chain X Y R,he]
  ring

theorem reveal (Y : Ω → β) (Q : Ω → α) (B : Ω → γ) (C : Ω → δ)
    (hμ : ∀ i, 0 < μ.prob i) :
    μ.cond Y C - μ.cond Y (pair Q C) ≤
    μ.cond Q (pair B C) + μ.cond B C - μ.cond (pair Q B) (pair Y C) := by
  have h := μ.cond_mono Y (X := pair (pair Q B) C) (Z := pair Q C) hμ (by
    intro i j he
    simp only [pair,Prod.mk.injEq] at *
    exact ⟨he.1.1,he.2⟩)
  rw [μ.chain Q B C,sub_add_cancel,← μ.swap_info Y (pair Q B) C]
  exact sub_le_sub_left h _

variable [AddCommGroup E]

theorem output_bound (Q W B : Ω → E) (R : Ω → δ) (hμ : ∀ i, 0 < μ.prob i) :
    μ.cond Q (pair B (pair W R)) ≤
      μ.cond Q R + μ.cond (W+B-Q) R - μ.cond (W+B) R := by
  have h₁ := μ.cond_mono Q (X := pair B (pair W R)) (Z := pair (W+B) R) hμ (by
    intro i j he
    simp only [pair,Prod.mk.injEq] at he
    simp [pair,he.1,he.2.1,he.2.2])
  have h₂ := μ.cond_mono (W+B-Q) (X := pair Q R) (Z := R) hμ
    (fun _ _ he => (Prod.mk.inj he).2)
  have he : μ.cond (pair Q (W+B)) R = μ.cond (pair (W+B-Q) Q) R := by
    apply cond_congr _ (fun _ _ => Iff.rfl)
    intro i j _
    simp only [pair,Prod.mk.injEq,Pi.sub_apply]
    rw [and_comm]
    exact and_congr_left (fun he => by rw [he,sub_left_inj])
  rw [μ.chain Q (W+B) R,he] at h₁
  rw [μ.chain] at h₂
  linarith only [h₁,h₂]

/-- Z is the signal, M the fixed noise and U,V two long noise
blocks. We add the label U+V and retain the entire noise pair in
the negative entropy term. No independence has yet been used. -/
theorem absorption_bound (Z M U V : Ω → E) (R : Ω → δ) (hμ : ∀ i, 0 < μ.prob i) :
    μ.cond Z (pair (Z+M) R) - μ.cond Z (pair (Z+U) (pair (Z+M) R)) ≤
    μ.cond (Z+U) R + μ.cond (M+V) R - μ.cond (Z+M+(U+V)) R -
      μ.cond (pair U V) (pair (pair Z M) R) + μ.cond (U+V) R := by
  have h := μ.reveal Z (Z+U) (U+V) (pair (Z+M) R) hμ
  have hb := μ.cond_mono (U+V) (X := pair (Z+M) R) (Z := R) hμ
    (fun _ _ he => (Prod.mk.inj he).2)
  have ho := μ.output_bound (Z+U) (Z+M) (U+V) R hμ
  have he : Z+M+(U+V)-(Z+U) = M+V := by abel
  rw [he] at ho
  have hn : μ.cond (pair (Z+U) (U+V)) (pair Z (pair (Z+M) R)) =
      μ.cond (pair U V) (pair (pair Z M) R) := by
    apply cond_congr
    · intro i j
      simp only [pair,Prod.mk.injEq,Pi.add_apply,and_assoc]
      exact and_congr_right (fun he => by rw [he,add_right_inj])
    · intro i j he
      have hz : Z i = Z j := (Prod.mk.inj he).1
      simp only [pair,Prod.mk.injEq,Pi.add_apply,hz,add_right_inj]
      exact and_congr_right (fun hu => by rw [hu,add_right_inj])
  rw [hn] at h
  linarith only [h,hb,ho]

end Law

/-- The analytic final step with all limits taken at the level of
the already normalized entropy profiles. -/
theorem absorption_limit (H G I : ℕ → ℝ)
    (hd : Antitone (fun m => H (m+1) - H m)) (hp : ∀ m, H m ≤ H (m+1))
    (hg : Antitone (fun m => G m - H m)) (hb : ∀ m, H m ≤ G m)
    (hi : ∀ m, 0 ≤ I m)
    (hu : ∀ m, I m ≤ H (m+1) + G m - G (2*m+1) - 2 * H m + H (2*m)) :
    Tendsto I atTop (𝓝 0) := by
  have hm := tendsto_atTop_ciInf hd ⟨0,by rintro _ ⟨m,rfl⟩; exact sub_nonneg.mpr (hp m)⟩
  have hn := tendsto_atTop_ciInf hg ⟨0,by rintro _ ⟨m,rfl⟩; exact sub_nonneg.mpr (hb m)⟩
  have ht : Tendsto (fun m : ℕ => 2*m) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop a] with m hm
    omega
  have ht' : Tendsto (fun m : ℕ => 2*m+1) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop a] with m hm
    omega
  have h := (hm.sub (hm.comp ht)).add (hn.sub (hn.comp ht'))
  simp only [sub_self,add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h hi
  intro m
  simp only [Function.comp_apply]
  linarith only [hu m]

end Erdos52.Information
