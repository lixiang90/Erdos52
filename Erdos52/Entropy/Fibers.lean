module

public import Erdos52.Entropy.Labels

/-! Removing normalization and handling exceptional fibers. -/
@[expose] public noncomputable section
namespace Erdos52.Recovery
open Information Information.Law Geometry Finset
open scoped Classical

variable {Ω Λ ι : Type} [Fintype Ω] [Fintype Λ] [Fintype ι]

omit [Fintype ι] in
theorem noise_lower (μ : Law Ω) (ν : Law Λ) (T : Ω → ι → ℚ) (G : Λ → ι → ℚ)
    (ht : ∀ i j, T i j ≠ 0) :
    ν.entropy G ≤ (μ.independent ν).entropy (product T G) := by
  let W := μ.independent ν
  have h : W.entropy (fun w => (T w.1,G w.2)) ≤
      W.entropy (pair (T ∘ Prod.fst) (product T G)) := by
    apply entropy_right
    intro i k he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    change T i.1 = T k.1 at h1
    refine Prod.ext h1 ?_
    funext j
    have e := congrFun h2 j
    unfold product at e
    rw [h1] at e
    exact mul_left_cancel₀ (ht _ _) e
  have e : W.Preserves μ Prod.fst := by
    intro f
    simpa only [mul_one,ν.total] using μ.product_expectation ν f (fun _ => 1)
  have h' := h.trans (W.subadditive _ _)
  rw [entropy_map _ _ e,μ.joint_entropy ν] at h'
  exact le_of_add_le_add_left h'

def normalize (a : ι → ℚ) (T : Ω → ι → ℚ) (i : Ω) (j : ι) := a j * T i j

omit [Fintype ι] in
theorem normalize_entropy (μ : Law Ω) (a : ι → ℚ) (ha : ∀ j, a j ≠ 0)
    (T : Ω → ι → ℚ) :
    μ.entropy (normalize a T) = μ.entropy T := by
  apply entropy_congr
  intro i k
  constructor
  · intro h
    funext j
    exact mul_left_cancel₀ (ha j) (congrFun h j)
  · intro h
    unfold normalize
    rw [h]

omit [Fintype ι] in
theorem normalize_output (μ : Law Ω) (ν : Law Λ) (a : ι → ℚ) (ha : ∀ j, a j ≠ 0)
    (T : Ω → ι → ℚ) (G : Λ → ι → ℚ) :
    (μ.independent ν).entropy (product (normalize a T) G) =
      (μ.independent ν).entropy (product T G) := by
  have h : product (normalize a T) G = normalize a (product T G) := by
    funext w j
    exact mul_assoc _ _ _
  rw [h,normalize_entropy _ _ ha]

def PerFiber (b : ℕ) (D ε L : ℝ) : Prop :=
  ∀ {Ω Λ ι : Type} [Fintype Ω] [Fintype Λ] [Fintype ι], Fintype.card ι = b →
    ∀ (μ : Law Ω) (ν : Law Λ) (T : Ω → ι → ℚ) (G : Λ → ι → ℚ)
      (a : ι → ℚ) (ℓ : ℝ), L ≤ ℓ → μ.entropy T + ν.entropy G ≤ D*ℓ →
    (∀ j, a j ≠ 0) → Admissible (normalize a (T ∘ (Subtype.val : μ.Active → Ω))) →
    (∀ i j, G i j ≠ 0) →
    μ.entropy T + ν.entropy G ≤ (μ.independent ν).entropy (product T G) + ε*ℓ

set_option maxHeartbeats 500000 in
theorem per_fiber (g : HypothesisG) (b : ℕ) (D ε : ℝ) (hD : 0 ≤ D) (he : 0 < ε) :
    ∃ L : ℝ, PerFiber b D ε L := by
  obtain ⟨L,hL⟩ := uniform_recovery g b D ε hD he
  refine ⟨L,?_⟩
  intro Ω Λ ι _ _ _ hb μ ν T G a ℓ hℓ hH ha hT hG
  let f := (Subtype.val : μ.Active → Ω)
  let f' := (Subtype.val : ν.Active → Λ)
  have ht : μ.trim.entropy (normalize a (T ∘ f)) = μ.entropy T :=
    (normalize_entropy _ _ ha _).trans (entropy_map _ _ μ.preserves_trim T)
  have hg : ν.trim.entropy (G ∘ f') = ν.entropy G := entropy_map _ _ ν.preserves_trim G
  have ho : (μ.trim.independent ν.trim).entropy (product (T ∘ f) (G ∘ f')) =
      (μ.independent ν).entropy (product T G) := entropy_map _ _ (μ.preserves_prod ν) (product T G)
  have h := hL hb μ.trim ν.trim (normalize a (T ∘ f)) (G ∘ f') ℓ hℓ (by rw [ht,hg]; exact hH)
    hT (fun i => hG i.val)
  rw [ht,hg,normalize_output _ _ _ ha,ho] at h
  exact h

end Erdos52.Recovery
