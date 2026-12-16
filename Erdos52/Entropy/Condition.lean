module

public import Erdos52.Entropy.Independent

/-! Conditional laws on finite spaces. The fallback at null labels is
irrelevant to expectations, and keeps the sample type fixed. -/
@[expose] public noncomputable section
namespace Erdos52.Information.Law
open Finset
open scoped Classical
variable {Ω α β γ : Type} [Fintype Ω] (μ : Law Ω)

def given (X : Ω → α) (i : Ω) : Law Ω :=
  if h : 0 < μ.atom X (X i) then
    { prob := fun j => (if X j = X i then μ.prob j else 0) / μ.atom X (X i)
      nonneg := fun j => div_nonneg (by split <;> [exact μ.nonneg _; exact le_rfl]) h.le
      total := by
        simp_rw [div_eq_mul_inv]
        rw [← sum_mul]
        exact mul_inv_cancel₀ h.ne' }
  else μ

theorem given_prob {X : Ω → α} {i : Ω} (h : 0 < μ.prob i) (j : Ω) :
    (μ.given X i).prob j = (if X j = X i then μ.prob j else 0) / μ.atom X (X i) := by
  simp [given,h.trans_le (μ.atom_ge X i)]

theorem given_eq {X : Ω → α} {i j : Ω} (h : X i = X j) : μ.given X i = μ.given X j := by
  unfold given
  simp only [h]

theorem given_atom (X : Ω → α) (Y : Ω → β) {i : Ω} (hi : 0 < μ.prob i) :
    (μ.given X i).atom Y (Y i) = μ.atom (pair Y X) (Y i,X i) / μ.atom X (X i) := by
  unfold atom mass
  simp_rw [μ.given_prob hi,div_eq_mul_inv]
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  by_cases hx : X j = X i <;> by_cases hy : Y j = Y i <;> simp [pair,hx,hy,atom,mass]

theorem tower (X : Ω → α) (hμ : ∀ i, 0 < μ.prob i) (f : Ω → Ω → ℝ)
    (hf : ∀ i j, X i = X j → f i j = f j j) :
    ∑ i, μ.prob i * (∑ j, (μ.given X i).prob j * f i j) =
    ∑ j, μ.prob j * f j j := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  calc
    _ = ∑ i, (if X i = X j then μ.prob i else 0) *
        (μ.prob j / μ.atom X (X j) * f j j) := by
      apply sum_congr rfl
      intro i _
      rw [μ.given_prob (hμ i)]
      by_cases he : X i = X j
      · simp [he,hf i j he]
      · simp [he,Ne.symm he]
    _ = _ := by
      rw [← sum_mul,← mul_assoc]
      change μ.atom X (X j) * (μ.prob j / μ.atom X (X j)) * f j j = _
      rw [mul_div_cancel₀ _ ((hμ j).trans_le (μ.atom_ge X j)).ne']

theorem cond_formula (Y : Ω → β) (X : Ω → α) (hμ : ∀ i, 0 < μ.prob i) :
    μ.cond Y X = ∑ i, μ.prob i * (-Real.log ((μ.given X i).atom Y (Y i))) := by
  unfold cond entropy
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [given_atom _ X Y (hμ i),Real.log_div
    (show μ.atom (pair Y X) (Y i, X i) ≠ 0 from ((hμ i).trans_le (μ.atom_ge (pair Y X) i)).ne')
    ((hμ i).trans_le (μ.atom_ge X i)).ne']
  change μ.prob i * (-Real.log (μ.atom (pair Y X) (Y i,X i))) -
    μ.prob i * (-Real.log (μ.atom X (X i))) = _
  ring

theorem cond_average (Y : Ω → β) (X : Ω → α) (hμ : ∀ i, 0 < μ.prob i) :
    μ.cond Y X = ∑ i, μ.prob i * (μ.given X i).entropy Y := by
  rw [μ.cond_formula Y X hμ]
  exact (μ.tower X hμ (fun i j => -Real.log ((μ.given X i).atom Y (Y j)))
    (fun _ _ he => by rw [μ.given_eq he])).symm

theorem given_support (Y : Ω → β) {X : Ω → α} {Z : Ω → γ} (hμ : ∀ i, 0 < μ.prob i)
    (h : ∀ i j, X i = X j → Z i = Z j) (i : Ω) (y : β)
    (hp : 0 < (μ.given X i).atom Y y) : 0 < (μ.given Z i).atom Y y := by
  have hex : ∃ j, X j = X i ∧ Y j = y := by
    by_contra! hn
    have hz : (μ.given X i).atom Y y = 0 := by
      apply sum_eq_zero
      intro j _
      rw [μ.given_prob (hμ i)]
      by_cases hx : X j = X i
      · simp [hn j hx]
      · simp [hx]
    exact hp.ne' hz
  obtain ⟨j,hj,rfl⟩ := hex
  apply lt_of_lt_of_le _ (atom_ge _ _ j)
  rw [μ.given_prob (hμ i),ite_eq_left (h _ _ hj)]
  exact div_pos (hμ j) ((hμ i).trans_le (μ.atom_ge Z i))

theorem cond_mono (Y : Ω → β) {X : Ω → α} {Z : Ω → γ} (hμ : ∀ i, 0 < μ.prob i)
    (h : ∀ i j, X i = X j → Z i = Z j) : μ.cond Y X ≤ μ.cond Y Z := by
  rw [μ.cond_average Y X hμ,μ.cond_formula Y Z hμ,← μ.tower X hμ
    (fun i j => -Real.log ((μ.given Z i).atom Y (Y j)))
    (fun i j he => by rw [μ.given_eq (h i j he)])]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg i)
  have hs (j) : Y j ∈ univ.image Y := mem_image_of_mem _ (mem_univ j)
  apply (μ.given X i).code_bound hs ((μ.given Z i).atom Y)
    (fun _ _ => atom_nonneg _ _ _) _ (atom_sum _ hs).le
  exact fun y _ hp => μ.given_support Y hμ h i y hp

theorem entropy_split {Y : Ω → β} {X : Ω → α} (h : ∀ i j, Y i = Y j → X i = X j) :
    μ.cond Y X = μ.entropy Y - μ.entropy X := by
  have he : μ.entropy (pair Y X) = μ.entropy Y := μ.entropy_congr
    (fun i j => by simp only [pair,Prod.mk.injEq]; exact and_iff_left_of_imp (h i j))
  unfold cond
  rw [he]

end Erdos52.Information.Law
