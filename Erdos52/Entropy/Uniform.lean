module

public import Erdos52.Entropy.Recovery

/-! Uniform o(log n) without a choice of sequence. The entropy budget
D ℓ can be supplied by polynomial support bounds with ℓ = log n. -/
@[expose] public noncomputable section

namespace Erdos52.Recovery
open Geometry Information

theorem error_parameters (D ε : ℝ) (hD : 0 ≤ D) (he : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ (1-θ)*D ≤ ε/2 := by
  let r := min (1/2) (ε / (2*(D+1)))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have h1 : r ≤ 1/2 := min_le_left _ _
  have h2 : r * (2*(D+1)) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 2*(D+1))).mp (min_le_right _ _)
  exact ⟨1-r,by linarith,by linarith,by linarith⟩

theorem absorb_error {D ε ℓ θ H C Z : ℝ}
    (he : 0 < ε) (ht : θ < 1) (hd : (1-θ)*D ≤ ε/2)
    (hl : 0 ≤ ℓ) (hC : 2*C/ε ≤ ℓ) (hH : H ≤ D*ℓ)
    (h : θ*H ≤ Z + C) : H ≤ Z + ε*ℓ := by
  have h1 := mul_le_mul_of_nonneg_right hd hl
  have h2 := mul_le_mul_of_nonneg_left hH (sub_nonneg.mpr ht.le)
  have h3 := (div_le_iff₀ he).mp hC
  linarith only [h,h1,h2,h3]

def UniformRecovery : Prop :=
  ∀ (b : ℕ) (D ε : ℝ), 0 ≤ D → 0 < ε → ∃ L : ℝ,
    ∀ {Ω Λ ι : Type} [Fintype Ω] [Fintype Λ] [Fintype ι],
      Fintype.card ι = b → ∀ (μ : Law Ω) (ν : Law Λ)
        (F : Ω → ι → ℚ) (G : Λ → ι → ℚ) (ℓ : ℝ),
      L ≤ ℓ → μ.entropy F + ν.entropy G ≤ D*ℓ →
      Admissible F → (∀ i j, G i j ≠ 0) →
      μ.entropy F + ν.entropy G ≤ (μ.independent ν).entropy (product F G) + ε*ℓ

theorem uniform_recovery (g : HypothesisG) : UniformRecovery := by
  intro b D ε hD he
  obtain ⟨θ,ht,ht',hd⟩ := error_parameters D ε hD he
  obtain ⟨C,hC,h⟩ := finite_recovery g b θ ht ht'
  refine ⟨2*C/ε,?_⟩
  intro Ω Λ ι _ _ _ hb μ ν F G ℓ hℓ hH hF hG
  exact absorb_error he ht' hd ((by positivity : 0 ≤ 2*C/ε).trans hℓ) hℓ hH
    (h hb μ ν F G hF hG)

end Erdos52.Recovery
