module

public import Erdos52.Entropy.Charge

/-! Entropy recovery for a nondegenerate sum of rationals. The sole
geometric premise is Hypothesis G. No limits or asymptotic notation
are needed for the finite estimate. -/
@[expose] public noncomputable section

namespace Erdos52.Recovery
open Finset Geometry Information Information.Law
open scoped Classical
variable {Ω Λ ι : Type} [Fintype Ω] [Fintype Λ] [Fintype ι]

theorem constant_case (μ : Law Ω) (ν : Law Λ)
    {F : Ω → ι → ℚ} {G : Λ → ι → ℚ} (hF : Admissible F)
    (hc : ∀ i j, F i = F j) {θ : ℝ} (ht : θ < 1) :
    μ.objective ν θ F G (product F G) ≤ 0 := by
  have hf : μ.entropy F = 0 := by
    rw [μ.entropy_const_mass F (c := 1) (fun _ => μ.mass_all (fun _ => hc _ _)),Real.log_one,neg_zero]
  have hp : (μ.independent ν).Preserves ν Prod.snd := by
    intro f
    simpa only [mul_one,μ.total,one_mul] using μ.product_expectation ν (fun _ => 1) f
  have h : ν.entropy G ≤ (μ.independent ν).entropy (product F G) := by
    rw [← entropy_map _ _ hp G]
    apply entropy_right
    intro i j hij
    funext k
    have he := congrFun hij k
    unfold product at he
    rw [hc i.1 j.1] at he
    exact mul_left_cancel₀ (hF.ne j.1 k) he
  unfold objective
  rw [hf,zero_add]
  exact sub_nonpos.mpr ((mul_le_of_le_one_left (ν.entropy_nonneg _) ht.le).trans h)

theorem potential_bound {θ γ : ℝ} (ht : 0 < θ) (ht' : θ < 1) (hg : 0 < γ)
    (hf : ∀ b, 2 ≤ b → b ≤ Fintype.card ι → Frequent b θ γ)
    (N : ℕ) :
    ∀ {Ω Λ : Type} [Fintype Ω] [Fintype Λ] (μ : Law Ω) (ν : Law Λ)
      (F : Ω → ι → ℚ) (G : Λ → ι → ℚ),
      Fintype.card Ω + Fintype.card Λ ≤ N →
      (∀ i, 0 < μ.prob i) → (∀ j, 0 < ν.prob j) →
      Admissible F → (∀ i j, G i j ≠ 0) →
      μ.objective ν θ F G (product F G) ≤ ((missing F).card : ℝ) * (Real.log 2 / γ) := by
  induction N with
  | zero =>
    intro Ω Λ _ _ μ ν F G hN
    have hz : Fintype.card Ω = 0 := by omega
    have hem := Fintype.card_eq_zero_iff.mp hz
    have := μ.total
    simp at this
  | succ N ih =>
    intro Ω Λ _ _ μ ν F G hN hm hn hF hG
    let D := Real.log 2 / γ
    have hd : 0 ≤ D := div_nonneg (Real.log_nonneg (by norm_num)) hg.le
    have step (p : Law Ω) (q : Law Λ)
        (hs : Fintype.card p.Active + Fintype.card q.Active ≤ N) :
        p.objective q θ F G (product F G) ≤
          ((missing (F ∘ (Subtype.val : p.Active → Ω))).card : ℝ) * D := by
      rw [← p.trim_objective q]
      exact ih p.trim q.trim _ _ hs p.trim_pos q.trim_pos
        ⟨fun i => hF.1 i.val,fun i => hF.2 i.val⟩ (fun i => hG i.val)
    by_cases hmax : μ.Maximal ν θ F G (product F G)
    · by_cases hc : ∀ i j, F i = F j
      · exact (constant_case μ ν hF hc ht').trans (mul_nonneg (by positivity) hd)
      push Not at hc
      obtain ⟨i,j,hij⟩ := hc
      obtain ⟨B⟩ := choose_block hF hij
      obtain ⟨P,hp,drop⟩ := descent hm hn hF hG hmax hf B
      apply μ.charge ν hm hn ht ht' hg hmax P hp
      intro i hi
      let p := μ.given (mark P) i
      have hP (j : p.Active) : P j.val := mark_eq (μ.given_active (hm i) j) hi
      have hdrop := drop (Subtype.val : p.Active → Ω) hP
      have hlt : Fintype.card p.Active < Fintype.card Ω := by
        apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
        intro hsur
        have hall (j : Ω) : P j := by obtain ⟨v,rfl⟩ := hsur j; exact hP v
        exact (lt_irrefl _ (drop id hall))
      have hsize : Fintype.card p.Active + Fintype.card ν.Active ≤ N := by
        have := ν.active_le
        omega
      have hdn : ((missing (F ∘ (Subtype.val : p.Active → Ω))).card : ℝ) + 1 ≤
          (missing F).card := by exact_mod_cast hdrop
      apply (step p ν hsize).trans
      change _ ≤ _ * D - D
      linarith only [mul_le_mul_of_nonneg_right hdn hd]
    · unfold Law.Maximal at hmax
      push Not at hmax
      obtain ⟨X,Y,i,j,hgt⟩ := hmax
      let p := μ.given X i
      let q := ν.given Y j
      have hs : Fintype.card p.Active + Fintype.card q.Active ≤ N := by
        have hp := p.active_le
        have hq := q.active_le
        by_cases he : p = μ
        · have hne : q ≠ ν := by
            intro h
            change _ < p.objective q _ _ _ _ at hgt
            rw [he,h] at hgt
            exact hgt.false
          have hsmall : Fintype.card q.Active < Fintype.card Λ := ν.given_small (hn j) hne
          omega
        · have hsmall : Fintype.card p.Active < Fintype.card Ω := μ.given_small (hm i) he
          omega
      have hsub := card_le_card (missing_subset F (Subtype.val : p.Active → Ω))
      exact hgt.le.trans ((step p q hs).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsub) hd))

def FiniteRecovery : Prop :=
  ∀ b : ℕ, ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Ω Λ ι : Type} [Fintype Ω] [Fintype Λ] [Fintype ι],
      Fintype.card ι = b → ∀ (μ : Law Ω) (ν : Law Λ)
        (F : Ω → ι → ℚ) (G : Λ → ι → ℚ),
      Admissible F → (∀ i j, G i j ≠ 0) →
      θ * (μ.entropy F + ν.entropy G) ≤ (μ.independent ν).entropy (product F G) + C

theorem finite_recovery (g : HypothesisG) : FiniteRecovery := by
  intro b θ ht ht'
  obtain ⟨γ,hg,hf⟩ := uniform_frequent g θ ht ht' b
  have hd : 0 ≤ Real.log 2 / γ := div_nonneg (Real.log_nonneg (by norm_num)) hg.le
  refine ⟨(2:ℝ)^b * (Real.log 2 / γ),mul_nonneg (by positivity) hd,?_⟩
  intro Ω Λ ι _ _ _ hb μ ν F G hF hG
  subst b
  rw [add_comm ((μ.independent ν).entropy _),← sub_le_iff_le_add]
  change μ.objective ν θ F G (product F G) ≤ _
  rw [← μ.trim_objective ν]
  have ha : Admissible (F ∘ (Subtype.val : μ.Active → Ω)) :=
    ⟨fun i => hF.1 i.val,fun i => hF.2 i.val⟩
  apply (potential_bound ht ht' hg hf _ μ.trim ν.trim _ _ le_rfl
    μ.trim_pos ν.trim_pos ha (fun j => hG j.val)).trans
  apply mul_le_mul_of_nonneg_right _ hd
  exact_mod_cast missing_le (F ∘ (Subtype.val : μ.Active → Ω))

end Erdos52.Recovery
