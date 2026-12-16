module

public import Erdos52.Entropy.Span
public import Erdos52.Entropy.Objective

/-! Obtain a uniform positive-probability restriction on which the
potential strictly decreases. The constants depend only on arity and θ. -/
@[expose] public noncomputable section

namespace Erdos52.Recovery
open Finset Geometry Information Information.Law
open scoped Classical
variable {Ω Λ ι : Type} [Fintype ι] [Fintype Ω] [Fintype Λ]

def product (F : Ω → ι → ℚ) (G : Λ → ι → ℚ) (w : Ω × Λ) (j : ι) :=
  F w.1 j * G w.2 j

def Frequent (b : ℕ) (θ γ : ℝ) : Prop :=
  ∀ {Ω Λ ι : Type} [Fintype Ω] [Fintype Λ] (μ : Law Ω) (ν : Law Λ)
    (F : Ω → ι → ℚ) (G : Λ → ι → ℚ)
    (U : Ω → Fin (b+1) → ℚ) (V : Λ → Fin (b+1) → ℚ),
    (∀ i, 0 < μ.prob i) → (∀ j, 0 < ν.prob j) →
    μ.Maximal ν θ F G (product F G) →
    (∀ i j, U i j ≠ 0) → (∀ i j, V i j ≠ 0) → (∀ i, ∑ j, U i j = 0) →
    reads F U → reads G V → reads (product F G) (product U V) →
    ∃ a : Fin b → ℚ, a ≠ 0 ∧
      γ ≤ μ.mass (fun i => ∑ j, a j * U i j.castSucc = 0)

theorem frequent (hg : HypothesisG) (b : ℕ) (hb : 2 ≤ b)
    (θ : ℝ) (hθ : 0 < θ) (ht : θ < 1) : ∃ γ : ℝ, 0 < γ ∧ Frequent b θ γ := by
  obtain ⟨α,ha,ha1,hspread⟩ := no_large_atom θ hθ ht
  obtain ⟨γ,hγ,hpop⟩ := popular_relation hg b hb α ha ha1
  refine ⟨γ,hγ,?_⟩
  intro Ω Λ ι _ _ μ ν F G U V hm hn hmax hu hv hs hF hG hO
  choose u c valid hc he using fun i => primitive (U i) (hu i) (hs i)
  have hq : Spread μ u α := by
    intro p hp j k z hz
    let _ : Fact p.Prime := ⟨hp⟩
    let X (i) := diffVal p j k (U i)
    let Y (i) := diffVal p j k (V i)
    have hx : reads F X := fun i l h => congrArg (diffVal p j k) (hF i l h)
    have hy : reads G Y := fun i l h => congrArg (diffVal p j k) (hG i l h)
    have add (w : Ω × Λ) : plus X Y w = diffVal p j k (product U V w) := by
      unfold plus X Y diffVal product
      rw [padicValRat.mul (hu _ _) (hv _ _),padicValRat.mul (hu _ _) (hv _ _)]
      ring
    have ho : reads (product F G) (plus X Y) := by
      intro i l h
      rw [add,add,hO i l h]
    have hQ := μ.query_of_maximal ν hm hn hmax hx hy ho
    have heq (i) : query p j k (u i) = X i := query_scale (hc i) (hu i) (he i) hp j k
    simp_rw [heq] at hz ⊢
    exact hspread μ ν hm hn X Y hQ z hz
  obtain ⟨a,hnz,h⟩ := hpop μ u valid hq
  refine ⟨a,hnz,h.trans (μ.mass_mono ?_)⟩
  intro i hi
  apply (mul_eq_zero.mp (show c i * (∑ j, a j * U i j.castSucc) = 0 from ?_)).resolve_left (hc i)
  rw [mul_sum]
  apply Eq.trans _ hi
  apply sum_congr rfl
  intro j _
  rw [he,mul_left_comm]

theorem uniform_frequent (hg : HypothesisG) (θ : ℝ) (hθ : 0 < θ) (ht : θ < 1) (n : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ b : ℕ, 2 ≤ b → b ≤ n → Frequent b θ γ := by
  induction n with
  | zero => exact ⟨1,one_pos,by intro b hb hn; omega⟩
  | succ n ih =>
    obtain ⟨γ,hg',hu⟩ := ih
    by_cases h : 2 ≤ n+1
    · obtain ⟨δ,hd,hf⟩ := frequent hg (n+1) h θ hθ ht
      refine ⟨min γ δ,lt_min hg' hd,?_⟩
      intro b hb hn Ω Λ ι _ _ μ ν F G U V hm hn' hx h1 h2 h3 h4 h5 h6
      rcases Nat.eq_or_lt_of_le hn with rfl|hl
      · obtain ⟨a,hz,hp⟩ := hf μ ν F G U V hm hn' hx h1 h2 h3 h4 h5 h6
        exact ⟨a,hz,(min_le_right _ _).trans hp⟩
      · obtain ⟨a,hz,hp⟩ := hu b hb (by omega) μ ν F G U V hm hn' hx h1 h2 h3 h4 h5 h6
        exact ⟨a,hz,(min_le_left _ _).trans hp⟩
    · exact ⟨1,one_pos,by intro b hb hn; omega⟩

def append (b : ℕ) (x : Fin b → ℚ) (z : ℚ) : Fin (b+1) → ℚ :=
  Fin.lastCases (motive := fun _ => ℚ) z x

theorem descent {F : Ω → ι → ℚ} {G : Λ → ι → ℚ} {θ γ : ℝ}
    {μ : Law Ω} {ν : Law Λ} (hm : ∀ i, 0 < μ.prob i) (hn : ∀ j, 0 < ν.prob j)
    (hF : Admissible F) (hG : ∀ i j, G i j ≠ 0)
    (hmax : μ.Maximal ν θ F G (product F G))
    (hf : ∀ b, 2 ≤ b → b ≤ Fintype.card ι → Frequent b θ γ)
    (B : BasisBlock F) :
    ∃ P : Ω → Prop, γ ≤ μ.mass P ∧
      ∀ {Δ : Type} (f : Δ → Ω), (∀ i, P (f i)) → (missing (F ∘ f)).card < (missing F).card := by
  let b := B.S.card
  let e : Fin b ≃ B.S := (Fintype.equivFinOfCardEq (Fintype.card_coe B.S)).symm
  let l (j : Fin b) := (e j).val
  have hl : Function.Injective l := Subtype.val_injective.comp e.injective
  have reindex (f : ι → ℚ) : ∑ j, f (l j) = ∑ j ∈ B.S, f j :=
    (e.sum_comp (fun j => f j.val)).trans (sum_finset_coe f B.S)
  let U := fun i => append b (fun j => B.c (l j) * F i (l j)) (-1)
  let V := fun i => append b (fun j => G i (l j)) 1
  have hu (i j) : U i j ≠ 0 := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [U,append]
    · simpa only [U,append,Fin.lastCases_castSucc] using
        mul_ne_zero (B.nonzero _ (e k).property) (hF.ne i (l k))
  have hv (i j) : V i j ≠ 0 := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [V,append]
    · simpa only [V,append,Fin.lastCases_castSucc] using hG i (l k)
  have hs (i) : ∑ j, U i j = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [U,append,Fin.lastCases_castSucc,Fin.lastCases_last]
    rw [reindex (fun j => B.c j * F i j),B.repr]
    norm_num
  have hx : reads F U := by intro i j h; unfold U; rw [h]
  have hy : reads G V := by intro i j h; unfold V; rw [h]
  have ho : reads (product F G) (product U V) := by
    intro w w' h
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [product,U,V,append]
    · simp only [product,U,V,append,Fin.lastCases_castSucc,mul_assoc]
      exact congrArg (B.c (l k) * ·) (congrFun h (l k))
  obtain ⟨a,ha,hp⟩ := hf b B.size (card_le_univ _) μ ν F G U V hm hn hmax hu hv hs hx hy ho
  refine ⟨_,hp,?_⟩
  intro Δ f hf'
  let d := Function.extend l a (fun _ => 0)
  have he (j) : d (l j) = a j := hl.extend_apply _ _ _
  apply B.drop f d
  · by_contra! hzero
    exact ha (funext fun j => (he j).symm.trans (hzero _ (e j).property))
  · intro i
    rw [← reindex (fun j => d j * (B.c j * F (f i) j))]
    simpa only [U,append,Fin.lastCases_castSucc,he] using hf' i

end Erdos52.Recovery
