module

public import Erdos52.Geometry.Tower
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Polynomial.Roots

/-! Positive relative dimension, proved directly in the affine charts.
A fixed ratio cuts out a hyperplane. An algebraic ratio over the prefix
would leave boundedly many such hyperplanes above a suitable prefix. -/
@[expose] public noncomputable section
namespace Erdos52.Geometry
open Finset
open scoped Classical
variable {b k : ℕ}

def combinations (T : Finset (Point b)) : (T → ℚ) →ₗ[ℚ] (Fin b → ℚ) where
  toFun c i := ∑ v : T, c v * (v.val i.castSucc : ℚ)
  map_add' := by
    intro c d
    funext i
    simp [add_mul,sum_add_distrib]
  map_smul' := by
    intro a c
    funext i
    simp [mul_assoc,mul_sum]

theorem General.span {S : Finset (Point b)} (h : General S) (hS : S.card = b) :
    Function.Surjective (combinations S) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [hS])).mp
  intro c d he
  let f (v : Point b) := if hv : v ∈ S then c ⟨v,hv⟩ - d ⟨v,hv⟩ else 0
  have hn : ∀ i : Fin b, ∑ v ∈ S, f v * (v i.castSucc : ℚ) = 0 := by
    intro i
    rw [← sum_coe_sort]
    simpa [f,sub_mul,sum_sub_distrib,combinations] using sub_eq_zero.mpr (congrFun he i)
  funext v
  have hz := h S (Subset.refl _) hS.le f hn v v.property
  simpa [f,sub_eq_zero] using hz

/-- A proper rational hyperplane contains at most b-1 points. -/
theorem General.hyperplane {S : Finset (Point b)} (h : General S)
    (a : Fin b → ℚ) (ha : a ≠ 0) (hzero : ∀ v ∈ S, dot a v = 0) : S.card < b := by
  by_contra! hb
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq hb
  apply ha
  funext i
  obtain ⟨c,hc⟩ := (h.subset ht).span he (fun j => if j = i then 1 else 0)
  have hz : ∑ j, a j * combinations T c j = 0 := by
    change ∑ j, a j * (∑ v : T, c v * (v.val j.castSucc : ℚ)) = 0
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro v _
    calc
      _ = c v * dot a v.val := by
        rw [dot,mul_sum]
        exact sum_congr rfl (fun j _ => mul_left_comm _ _ _)
      _ = 0 := by rw [hzero v.val (ht v.property),mul_zero]
  simpa [hc] using hz

def ratio (z : Point b) (i : Fin b) : ℚ := -(z i.succ : ℚ) / (z 0 : ℚ)

theorem General.fiber {S : Finset (Point b)} (h : General S)
    (hv : ∀ z ∈ S, Valid z) (hb : 2 ≤ b) (r : ℚ) :
    (S.filter (fun z => ratio z ⟨0,by omega⟩ = r)).card < b := by
  let i : Fin b := ⟨0,by omega⟩
  let j : Fin b := ⟨1,by omega⟩
  have hji : j ≠ i := by simp [j,i]
  let a (l : Fin b) : ℚ := (if l = i then r else 0) + (if l = j then 1 else 0)
  apply (h.subset (filter_subset _ _)).hyperplane a
  · intro he
    simpa [a,hji] using congrFun he j
  intro z hz
  obtain ⟨hz,hr⟩ := mem_filter.mp hz
  have hn : (z 0 : ℚ) ≠ 0 := by exact_mod_cast (hv z hz).2.1 0
  have e := (div_eq_iff hn).mp hr
  simp [dot,a,add_mul,sum_add_distrib]
  change r * (z 0 : ℚ) + (z i.succ : ℚ) = 0
  rw [← e,neg_add_cancel]

def prefixHom (b k : ℕ) : Test b k →+* Test b (k+1) :=
  (MvPolynomial.rename (Prod.map Fin.castSucc id)).toRingHom

theorem prefixHom_eval (v : Fin k → Point b) (z : Point b) :
    (evaluate (insertLast v z)).comp (prefixHom b k) = evaluate v := by
  ext p <;> simp [prefixHom,evaluate,chart,insertLast]

/-- In the generic fiber the first affine coordinate is transcendental
over the prefix ring. This formulation also clears all denominators. -/
theorem Tower.transcendental {I : Ideals b} (h : Tower I) (hb : 2 ≤ b)
    (p : Polynomial (Test b k))
    (hp : p.eval₂ (prefixHom b k) (MvPolynomial.X (Fin.last k,⟨0,by omega⟩)) ∈ I (k+1)) :
    ∀ n, p.coeff n ∈ I k := by
  intro n
  by_contra hn
  obtain ⟨v,_,hne,S,hs,hg,hv⟩ := h.abundant k (p.natDegree*b+1) _ hn
  let q := p.map (evaluate v)
  have hq : q ≠ 0 := by
    intro h0
    apply hne
    rw [← Polynomial.coeff_map,show p.map (evaluate v) = 0 from h0,Polynomial.coeff_zero]
  let i : Fin b := ⟨0,by omega⟩
  let R := q.roots.toFinset
  let F (r : ℚ) := S.filter (fun z => ratio z i = r)
  have hsub : S ⊆ R.biUnion F := by
    intro z hz
    refine mem_biUnion.mpr ⟨ratio z i,?_,mem_filter.mpr ⟨hz,rfl⟩⟩
    rw [show R = q.roots.toFinset from rfl, Multiset.mem_toFinset,Polynomial.mem_roots hq]
    change Polynomial.eval (ratio z i) (p.map (evaluate v)) = 0
    rw [Polynomial.eval_map]
    have he := RingHom.mem_ker.mp ((hv z hz).2 hp)
    rw [Polynomial.hom_eval₂,prefixHom_eval] at he
    have he' : evaluate (insertLast v z) (MvPolynomial.X (Fin.last k,i)) = ratio z i := by
      simp [evaluate,chart,insertLast,ratio]
    rw [he'] at he
    exact he
  have hR : R.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' q).trans
      Polynomial.natDegree_map_le)
  have ht : S.card ≤ p.natDegree*b := calc
    _ ≤ ∑ r ∈ R, (F r).card := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _r ∈ R, b := sum_le_sum (fun r _ => (hg.fiber (fun z hz => (hv z hz).1) hb r).le)
    _ = R.card*b := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hR
  omega

end Erdos52.Geometry
