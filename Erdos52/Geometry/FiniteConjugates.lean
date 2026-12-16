module

public import Erdos52.Geometry.Wronskian
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.BigOperators

/-! The images of an algebraic coefficient vector under embeddings
over a fixed base have uniformly bounded cardinality. Hence arbitrarily
many images of a point in general position exclude a linear relation
even over the relative algebraic closure. -/
@[expose] public noncomputable section
namespace Erdos52.Geometry
open Finset
open scoped Classical

variable {K P : Type} [Field K] [Field P] {b : ℕ}

/-- Linear independence over the relative algebraic closure in P,
expressed using an explicit base field embedding. -/
def IndependentOver (ι : K →+* P) (u : Fin b → P) : Prop :=
  ∀ c : Fin b → P, (∀ i, ∃ p : Polynomial K, p ≠ 0 ∧ p.eval₂ ι (c i) = 0) →
    (∑ i, c i * u i) = 0 → c = 0

theorem finite_conjugates (ι : K →+* P) (u : Fin b → P)
    (L : ℕ → Type) [∀ m, Field (L m)] (φ : ∀ m, Fin m → P →+* L m)
    (hbase : ∀ m i j, (φ m i).comp ι = (φ m j).comp ι)
    (hpos : ∀ m (S : Finset (Fin m)) (a : Fin b → L m), a ≠ 0 →
      (∀ j ∈ S, (∑ i, a i * φ m j (u i)) = 0) → S.card < b) :
    IndependentOver ι u := by
  intro c hc he
  by_contra hn
  choose p hp hp' using hc
  let M := ∏ i, (p i).natDegree
  let m := b * M + 1
  let ψ := (φ m ⟨0,Nat.zero_lt_succ _⟩).comp ι
  let roots (i : Fin b) := ((p i).map ψ).roots.toFinset
  let f (j : Fin m) : Fin b → L m := fun i => φ m j (c i)
  have hsub : univ.image f ⊆ Fintype.piFinset roots := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    apply Fintype.mem_piFinset.mpr
    intro i
    unfold roots
    rw [Multiset.mem_toFinset,
      Polynomial.mem_roots (Polynomial.map_ne_zero (hp i))]
    change Polynomial.eval (φ m j (c i)) ((p i).map ψ) = 0
    have hψ : ψ = (φ m j).comp ι := hbase _ _ _
    rw [Polynomial.eval_map,hψ,← Polynomial.hom_eval₂,hp' i,map_zero]
  have hcard : (univ.image f).card ≤ M := by
    apply (card_le_card hsub).trans
    rw [Fintype.card_piFinset]
    exact prod_le_prod (fun i _ => (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))
  have hsmall : ∀ a ∈ univ.image f, (univ.filter (fun j => f j = a)).card ≤ b := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    have hnj : f j ≠ 0 := by
      intro hz
      apply hn
      funext i
      apply (φ m j).injective
      rw [Pi.zero_apply,map_zero]
      exact congrFun hz i
    apply le_of_lt
    apply hpos m _ _ hnj
    intro l hl
    rw [← (mem_filter.mp hl).2]
    have e := congrArg (φ m l) he
    simpa only [map_sum,map_mul,map_zero] using e
  have hh := (card_le_mul_card_image univ b hsmall).trans (Nat.mul_le_mul_left b hcard)
  rw [card_univ,Fintype.card_fin] at hh
  exact Nat.not_succ_le_self _ hh

theorem IndependentOver.wronskian {ι : K →+* P} {u : Fin b → P} (h : IndependentOver ι u)
    [Algebra ℚ P] {J : Type} (D : J → Derivation ℚ P P)
    (hd : ∀ x, (∀ a, D a x = 0) → ∃ p : Polynomial K, p ≠ 0 ∧ p.eval₂ ι x = 0) :
    ∃ w : Fin b → List J, (∀ i, (w i).length ≤ i.val) ∧
      (Matrix.of (Differential.row D u ∘ w)).det ≠ 0 :=
  Differential.wronskian D u (fun c hc => h c (fun i => hd _ (fun a => hc a i)))

end Erdos52.Geometry
