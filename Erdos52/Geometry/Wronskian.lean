module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.Linarith

/-! A generalized Wronskian lemma for a family of derivations. At a
stalled step take a shortest relation on the selected rows. Normalizing
one nonzero coefficient forces all coefficients to be constants. -/
@[expose] public noncomputable section
namespace Erdos52.Geometry.Differential
open Finset
open scoped Classical
variable {K J : Type} [Field K] {b k : ℕ}

def pairing (c : Fin b → K) : (Fin b → K) →ₗ[K] K where
  toFun x := ∑ j, c j * x j
  map_add' := by intro x y; simp [mul_add,sum_add_distrib]
  map_smul' := by intro a x; simp [mul_sum,mul_left_comm]

def orthogonal (M : Fin k → Fin b → K) : (Fin b → K) →ₗ[K] (Fin k → K) where
  toFun c i := pairing c (M i)
  map_add' := by intro c d; funext i; simp [pairing,add_mul,sum_add_distrib]
  map_smul' := by intro a c; funext i; simp [pairing,mul_sum,mul_assoc]

def supp (c : Fin b → K) := univ.filter (fun j => c j ≠ 0)

theorem short_relation (M : Fin k → Fin b → K) (h : k < b) :
    ∃ c : Fin b → K, orthogonal M c = 0 ∧ (∃ j, c j = 1) ∧
      ∀ d, orthogonal M d = 0 → supp d ⊂ supp c → d = 0 := by
  have hn : ¬ Function.Injective (orthogonal M) := by
    intro hin
    have := LinearMap.finrank_le_finrank_of_injective hin
    simp only [Module.finrank_pi,Fintype.card_fin] at this
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨a,d,he,hne⟩ := hn
  let P := fun n => ∃ c, orthogonal M c = 0 ∧ c ≠ 0 ∧ (supp c).card = n
  have hP : ∃ n, P n := ⟨_,a-d,by rw [map_sub,he,sub_self],sub_ne_zero.mpr hne,rfl⟩
  obtain ⟨v,hv,hv0,hmin⟩ := Nat.find_spec hP
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv0
  change v i ≠ 0 at hi
  let c := (v i)⁻¹ • v
  have hs : supp c = supp v := by ext j; simp [supp,c,hi]
  refine ⟨c,by simp [c,hv],⟨i,by simp [c,hi]⟩,?_⟩
  intro z hz hsub
  by_contra hne'
  have hh := card_lt_card hsub
  rw [hs,hmin] at hh
  exact hh.not_ge (Nat.find_min' hP ⟨z,hz,hne',rfl⟩)

variable [Algebra ℚ K] (D : J → Derivation ℚ K K) (u : Fin b → K)

def row : List J → Fin b → K
  | [] => u
  | a :: w => fun i => D a (row w i)

def OverConstants : Prop :=
  ∀ c : Fin b → K, (∀ a i, D a (c i) = 0) → pairing c u = 0 → c = 0

theorem differentiate (c x : Fin b → K) (a : J) :
    D a (pairing c x) = pairing c (fun i => D a (x i)) + pairing (fun i => D a (c i)) x := by
  change D a (∑ i, c i * x i) = (∑ i, c i * D a (x i)) + ∑ i, D a (c i) * x i
  rw [map_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm (x i)]

theorem next_word (hu : OverConstants D u) (hk : k < b)
    (w : Fin k → List J) (hw : ∀ i, (w i).length ≤ i.val) :
    ∃ v : List J, v.length ≤ k ∧ row D u v ∉ Submodule.span K (Set.range (row D u ∘ w)) := by
  by_contra! hall
  let M := row D u ∘ w
  obtain ⟨c,hc,⟨j,hj⟩,hmin⟩ := short_relation M hk
  have hker : Submodule.span K (Set.range M) ≤ LinearMap.ker (pairing c) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact congrFun hc i
  have hz (v) (hv : List.length v ≤ k) : pairing c (row D u v) = 0 := hker (hall v hv)
  have hconst (a : J) : (fun i => D a (c i)) = 0 := by
    apply hmin
    · funext i
      change pairing (fun l => D a (c l)) (row D u (w i)) = 0
      have h0 := differentiate D c (row D u (w i)) a
      have h1 : pairing c (row D u (w i)) = 0 := congrFun hc i
      have h2 : pairing c (fun l => D a (row D u (w i) l)) = 0 :=
        hz (a :: w i) (by simp; have := hw i; omega)
      rw [h1,map_zero,h2,zero_add] at h0
      exact h0.symm
    · refine ⟨?_,?_⟩
      · intro i hi
        simp only [supp,mem_filter,mem_univ,true_and] at hi ⊢
        exact fun h => hi (by rw [h,map_zero])
      · intro sub
        have h0 := sub (show j ∈ supp c by simp [supp,hj])
        simp [supp,hj] at h0
  have he := hu c (fun a i => congrFun (hconst a) i) (hz [] (by simp))
  simp [he] at hj

theorem independent_rows (hu : OverConstants D u) (k : ℕ) (hk : k ≤ b) :
    ∃ w : Fin k → List J, (∀ i, (w i).length ≤ i.val) ∧ LinearIndependent K (row D u ∘ w) := by
  induction k with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0,linearIndependent_empty_type⟩
  | succ k ih =>
    obtain ⟨w,hw,hi⟩ := ih (by omega)
    obtain ⟨v,hv,hn⟩ := next_word D u hu hk w hw
    let f : Fin (k+1) → List J := Fin.snoc (α := fun _ => List J) w v
    refine ⟨f,?_,?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [f] using hv
      · simpa [f] using hw j
    · have he : row D u ∘ f = Fin.snoc (α := fun _ => Fin b → K) (row D u ∘ w) (row D u v) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [f]
      rw [he]
      exact hi.finSnoc hn

theorem wronskian (hu : OverConstants D u) :
    ∃ w : Fin b → List J, (∀ i, (w i).length ≤ i.val) ∧
      (Matrix.of (row D u ∘ w)).det ≠ 0 := by
  obtain ⟨w,hw,hi⟩ := independent_rows D u hu b le_rfl
  refine ⟨w,hw,?_⟩
  have h : IsUnit (Matrix.of (row D u ∘ w)) := Matrix.linearIndependent_row_iff_isUnit.mp hi
  exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero

end Erdos52.Geometry.Differential
