module

public import Erdos52.Entropy.Absorption

/-! Conditional entropy of sums in an abelian group. These inequalities
give the signs and monotonicity needed in the long-observation limit. -/
@[expose] public noncomputable section
namespace Erdos52.Information.Law
open Finset
open scoped Classical
variable {Ω α β γ δ E : Type} [Fintype Ω] (μ : Law Ω)

/-- Factorization at the sampled values under the conditional laws. -/
def Factors (X : Ω → α) (Y : Ω → β) (R : Ω → γ) : Prop :=
  ∀ i, (μ.given R i).atom (pair X Y) (X i,Y i) =
    (μ.given R i).atom X (X i) * (μ.given R i).atom Y (Y i)

theorem cond_add {X : Ω → α} {Y : Ω → β} {R : Ω → γ}
    (hμ : ∀ i, 0 < μ.prob i) (hf : μ.Factors X Y R) :
    μ.cond (pair X Y) R = μ.cond X R + μ.cond Y R := by
  rw [μ.cond_formula _ _ hμ,μ.cond_formula _ _ hμ,μ.cond_formula _ _ hμ,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hi : 0 < (μ.given R i).prob i := by
    rw [μ.given_prob (hμ i),ite_eq_left rfl]
    exact div_pos (hμ i) ((hμ i).trans_le (μ.atom_ge _ i))
  simp only [pair,hf i]
  rw [Real.log_mul (hi.trans_le (atom_ge _ X i)).ne' (hi.trans_le (atom_ge _ Y i)).ne']
  ring

theorem cond_subadditive (X : Ω → α) (Y : Ω → β) (R : Ω → γ)
    (hμ : ∀ i, 0 < μ.prob i) : μ.cond (pair X Y) R ≤ μ.cond X R + μ.cond Y R := by
  have h := μ.cond_mono X (X := pair Y R) (Z := R) hμ (fun _ _ e => (Prod.mk.inj e).2)
  rw [μ.chain] at h
  linarith only [h]

theorem common_label (X : Ω → α) (Y : Ω → β) (R : Ω → γ) (L : Ω → δ)
    (hμ : ∀ i, 0 < μ.prob i)
    (hx : ∀ i j, X i = X j → L i = L j) (hy : ∀ i j, Y i = Y j → L i = L j) :
    μ.cond (pair X Y) R + μ.cond L R ≤ μ.cond X R + μ.cond Y R := by
  have h := μ.cond_mono X (X := pair Y R) (Z := pair L R) hμ (by
    intro i j e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    exact Prod.ext (hy i j h₁) h₂)
  have he : μ.cond (pair X L) R = μ.cond X R := by
    apply cond_congr _ (fun _ _ => Iff.rfl)
    intro i j _
    simp only [pair,Prod.mk.injEq]
    exact and_iff_left_of_imp (hx i j)
  rw [μ.chain,μ.chain,he] at h
  linarith only [h]

variable [AddCommGroup E]

theorem sum_mono (X Y : Ω → E) (R : Ω → γ) (hμ : ∀ i, 0 < μ.prob i)
    (hf : μ.Factors X Y R) : μ.cond X R ≤ μ.cond (X+Y) R := by
  have he : μ.cond (pair (X+Y) Y) R = μ.cond (pair X Y) R := by
    apply cond_congr _ (fun _ _ => Iff.rfl)
    intro i j _
    simp only [pair,Prod.mk.injEq,Pi.add_apply]
    exact and_congr_left (fun e => by rw [e,add_left_inj])
  have h := μ.cond_subadditive (X+Y) Y R hμ
  rw [he,μ.cond_add hμ hf] at h
  exact le_of_add_le_add_right h

/-- The common label is X+Y+Z. The two observations (X+Y,Z) and
(X+Z,Y) together recover the triple. -/
theorem diminishing (X Y Z : Ω → E) (R : Ω → γ) (hμ : ∀ i, 0 < μ.prob i)
    (hy : μ.Factors X Y R) (hz : μ.Factors (pair X Y) Z R) :
    μ.cond (X+Y+Z) R - μ.cond (X+Z) R ≤ μ.cond (X+Y) R - μ.cond X R := by
  let A := pair (X+Y) Z
  let B := pair (X+Z) Y
  have h := μ.common_label A B R (X+Y+Z) hμ (by
    intro i j he
    exact congrArg₂ (· + ·) (Prod.mk.inj he).1 (Prod.mk.inj he).2) (by
    intro i j he
    rw [add_right_comm X Y Z]
    exact congrArg₂ (· + ·) (Prod.mk.inj he).1 (Prod.mk.inj he).2)
  have he : μ.cond (pair A B) R = μ.cond (pair (pair X Y) Z) R := by
    apply cond_congr _ (fun _ _ => Iff.rfl)
    intro i j _
    simp only [A,B,pair,Prod.mk.injEq,Pi.add_apply]
    constructor
    · rintro ⟨⟨e,hz'⟩,_,hy'⟩
      rw [hy'] at e
      exact ⟨⟨add_right_cancel e,hy'⟩,hz'⟩
    · rintro ⟨⟨hx,hy'⟩,hz'⟩
      simp [hx,hy',hz']
  rw [he,μ.cond_add hμ hz,μ.cond_add hμ hy] at h
  unfold A B at h
  linarith only [h,μ.cond_subadditive (X+Y) Z R hμ,μ.cond_subadditive (X+Z) Y R hμ]

theorem independent_absorption (Z M U V : Ω → E) (R : Ω → γ)
    (hμ : ∀ i, 0 < μ.prob i) (hu : μ.Factors U V R)
    (hn : μ.Factors (pair U V) (pair Z M) R) :
    μ.cond Z (pair (Z+M) R) - μ.cond Z (pair (Z+U) (pair (Z+M) R)) ≤
    μ.cond (Z+U) R + μ.cond (M+V) R - μ.cond (Z+M+(U+V)) R -
      (μ.cond U R + μ.cond V R) + μ.cond (U+V) R := by
  have h := μ.absorption_bound Z M U V R hμ
  rw [μ.chain (pair U V) (pair Z M) R,μ.cond_add hμ hn,add_sub_cancel_right,
    μ.cond_add hμ hu] at h
  exact h

end Erdos52.Information.Law
