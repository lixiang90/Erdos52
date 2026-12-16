module

public import Erdos52.Entropy.Fibers

/-! Working form of entropy recovery. The exception cost depends on
the support of the terms, independently of the support of the noise. -/
@[expose] public noncomputable section
namespace Erdos52.Recovery
open Information Information.Law Geometry Finset
open scoped Classical

variable {Ω Λ ι : Type} [Fintype Ω] [Fintype Λ] [Fintype ι]

def GoodSum (v : ι → ℚ) : Prop :=
  ∑ j, v j = 1 ∧ ∀ S : Finset ι, S.Nonempty → ∑ j ∈ S, v j ≠ 0

def IndependentCoordinates (ν : Law Λ) (G : Λ → ι → ℚ) : Prop :=
  ∀ i, ν.atom G (G i) = ∏ j, ν.atom (fun w => G w j) (G i j)

theorem coordinates_add {ν : Law Λ} {G : Λ → ι → ℚ} (hn : ∀ i, 0 < ν.prob i)
    (hind : IndependentCoordinates ν G) :
    ν.entropy G = ∑ j, ν.entropy (fun w => G w j) := by
  unfold entropy
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  change ν.prob i * (-Real.log (ν.atom G (G i))) = _
  rw [hind,Real.log_prod (fun j _ =>
    ((hn i).trans_le (ν.atom_ge (fun w => G w j) i)).ne'),← sum_neg_distrib,mul_sum]
  rfl

def LabeledRecovery : Prop :=
  ∀ (b : ℕ) (D ε : ℝ), 0 ≤ D → 0 < ε → ∃ L : ℝ,
  ∀ {Ω Λ ι α β : Type} [Fintype Ω] [Fintype Λ] [Fintype ι], Fintype.card ι = b →
    ∀ (μ : Law Ω) (ν : Law Λ) (T : Ω → ι → ℚ) (G : Λ → ι → ℚ)
      (Z : Ω → α) (Z' : ι → Ω → β) (a : α → ι → ℚ)
      (P : Ω → Prop) (s : Finset (ι → ℚ)) (ℓ : ℝ),
    (∀ i, 0 < μ.prob i) → (∀ i, 0 < ν.prob i) →
    (∀ i j, T i j ≠ 0) → (∀ i j, G i j ≠ 0) → IndependentCoordinates ν G →
    (∀ j, reads Z (Z' j)) → (∀ i j, a (Z i) j ≠ 0) →
    (∀ i, P i → GoodSum (normalize (a (Z i)) T i)) →
    (∀ i, T i ∈ s) → 0 < s.card → Real.log s.card + ν.entropy G ≤ D*ℓ → L ≤ ℓ →
    μ.cond T Z ≤ (∑ j, ((μ.independent ν).cond
      (fun w => product T G w j) (Z' j ∘ Prod.fst) - ν.entropy (fun i => G i j))) +
      ε*ℓ + μ.mass (fun i => ¬ P i) * Real.log s.card

set_option maxHeartbeats 650000 in
theorem labeled_recovery (g : HypothesisG) : LabeledRecovery := by
  intro b D ε hD he
  obtain ⟨L,hf⟩ := per_fiber g b D (ε/2) hD (by positivity)
  refine ⟨max L (2 * Real.log 2 / ε),?_⟩
  intro Ω Λ ι α β _ _ _ hb μ ν T G Z Z' a P s ℓ hm hn ht hg hind hZ ha hgood hs hpos hD' hℓ
  obtain ⟨hl,hle⟩ := max_le_iff.mp hℓ
  have hs0 : 0 ≤ Real.log (s.card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ s.card from hpos))
  have hl0 : 0 ≤ ℓ := (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
    he.le).trans hle
  let W := pair Z (mark P)
  let O := product T G
  let R := μ.independent ν
  let K := Real.log (s.card : ℝ)
  let noise := ν.entropy G
  have fiber (i) :
      (μ.given W i).entropy T + noise ≤ ((μ.given W i).independent ν).entropy O +
        ε/2*ℓ + (if ¬ P i then (1:ℝ) else 0) * K := by
    have hu := (μ.given W i).entropy_le_log hs hpos
    by_cases hi : P i
    · have hnz (j : (μ.given W i).Active) :
          GoodSum (normalize (a (Z i)) T j.val) := by
        have h := μ.given_active (X := W) (hm i) j
        have hz : Z j.val = Z i := congrArg Prod.fst h
        have hp : P j.val := mark_eq (congrArg Prod.snd h) hi
        rw [← hz]
        exact hgood j.val hp
      have had : Admissible (normalize (a (Z i)) (T ∘
          (Subtype.val : (μ.given W i).Active → Ω))) :=
        ⟨fun j => (hnz j).1,fun j => (hnz j).2⟩
      rw [ite_eq_right (not_not.mpr hi),zero_mul,add_zero]
      exact hf hb (μ.given W i) ν T G (a (Z i)) ℓ hl
        ((add_le_add_left hu _).trans hD') (ha i) had hg
    · rw [ite_eq_left hi,one_mul]
      have hnoise : noise ≤ ((μ.given W i).independent ν).entropy O :=
        noise_lower _ _ _ _ ht
      change (μ.given W i).entropy T ≤ K at hu
      have h0 : 0 ≤ ε/2*ℓ := by positivity
      linarith only [hu,h0,hnoise]
  have hsum : μ.cond T W + noise ≤ R.cond O (W ∘ Prod.fst) + ε/2*ℓ +
      μ.mass (fun i => ¬ P i) * K := by
    have h := sum_le_sum (s := univ)
      (fun i _ => mul_le_mul_of_nonneg_left (fiber i) (μ.nonneg i))
    rw [μ.cond_average T W hm,μ.cond_product ν O W hm hn]
    simp_rw [mul_add,← mul_assoc,sum_add_distrib,← sum_mul] at h
    have hb' : (∑ i, μ.prob i * (if ¬ P i then (1:ℝ) else 0)) =
        μ.mass (fun i => ¬ P i) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : P i <;> simp [hi]
    simpa only [μ.total,one_mul,hb'] using h
  have hr (w) : 0 < R.prob w := mul_pos (hm w.1) (hn w.2)
  have hco := R.cond_coords O (W ∘ Prod.fst) (fun j => Z' j ∘ Prod.fst) hr
    (fun j _ _ he => hZ j _ _ (congrArg Prod.fst he))
  have hmark : μ.cond T Z ≤ μ.cond T W + Real.log 2 := μ.add_mark T Z P
  have hle' := (div_le_iff₀ he).mp hle
  rw [sum_sub_distrib,← coordinates_add hn hind]
  unfold K O R noise at *
  linarith only [hco,hmark,hsum,hle']

end Erdos52.Recovery
