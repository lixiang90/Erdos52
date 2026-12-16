module

public import Erdos52.Geometry.FieldBasis
public import Erdos52.Geometry.Detection

/-! Relative derivatives dual to the dlog of a chosen transcendence
basis. Their common constants are algebraic over the base field. -/
@[expose] public noncomputable section
namespace Erdos52.Geometry
open Finset TrivSqZeroExt
open scoped DualNumber Classical

variable {K P J : Type} [Field K] [Field P] [CharZero P] [Algebra ℚ P]
  {ι : K →+* P} {x : J → P}

theorem FieldBasis.derivation (hx : FieldBasis ι x) (y : J → P) :
    ∃ D : Relative ι, ∀ j, D.val (x j) = y j := by
  let _ := ι.toAlgebra
  change IsTranscendenceBasis K x at hx
  let f := (MvPolynomial.aeval (R := K) x).toRingHom
  let g := (MvPolynomial.aeval (R := K)
    (fun j => (inl (x j) + inr (y j) : P[ε]))).toRingHom
  have hi : Function.Injective f := algebraicIndependent_iff_injective_aeval.mp hx.1
  have hfg : (fstHom P P P).toRingHom.comp g = f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [f,g,TrivSqZeroExt.algebraMap_eq_inl']
    · intro j
      simp [f,g]
  obtain ⟨d,hfst,hval⟩ := dual_lift f hi g (fun r => DFunLike.congr_fun hfg r)
  refine ⟨⟨derivation_of_dual d hfst,?_⟩,?_⟩
  · intro a
    change snd (d (ι a)) = 0
    have h := hval (MvPolynomial.C a)
    simp only [f,g,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_C,
      TrivSqZeroExt.algebraMap_eq_inl'] at h
    exact congrArg snd h
  · intro j
    change snd (d (x j)) = y j
    have h := hval (MvPolynomial.X j)
    simp only [f,g,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X] at h
    rw [h,snd_add,snd_inl,snd_inr,zero_add]

/-- A relative derivation killing a transcendence basis is zero.
It vanishes on the intermediate field by induction, then on the
separable algebraic extension by formal unramifiedness. -/
theorem FieldBasis.ext_zero (hx : FieldBasis ι x) (D : Relative ι)
    (hd : ∀ j, D.val (x j) = 0) (z : P) : D.val z = 0 := by
  let _ := ι.toAlgebra
  change IsTranscendenceBasis K x at hx
  let F := IntermediateField.adjoin K (Set.range x)
  have hf (a : F) : D.val a.val = 0 := by
    refine IntermediateField.adjoin_induction K (motive := fun v _ => D.val v = 0)
      ?_ D.property ?_ ?_ ?_ a.property
    · rintro _ ⟨j,rfl⟩
      exact hd j
    · intro v w _ _ hv hw
      rw [map_add,hv,hw,zero_add]
    · intro v _ hv
      rw [Derivation.leibniz_inv,hv,smul_zero]
    · intro v w _ _ hv hw
      rw [Derivation.leibniz,hv,hw,smul_zero,smul_zero,zero_add]
  have : Algebra.IsAlgebraic F P := hx.isAlgebraic_field
  have : Algebra.FormallyUnramified F P := .of_isSeparable _ _
  let L : P →ₗ[F] P := {
    toFun := D.val
    map_add' := D.val.map_add
    map_smul' := by
      intro a v
      change D.val (a.val * v) = a.val * D.val v
      rw [Derivation.leibniz,hf,smul_zero,add_zero,smul_eq_mul] }
  let d : Derivation F P P := Derivation.mk' L D.val.leibniz
  change d z = 0
  rw [← d.liftKaehlerDifferential_comp_D z,
    Subsingleton.elim (KaehlerDifferential.D F P z) 0,map_zero]

omit [CharZero P] in
theorem sum_deriv (s : Finset J) (D : J → Derivation ℚ P P) (z : P) :
    (∑ i ∈ s, D i) z = ∑ i ∈ s, D i z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [sum_insert hi,sum_insert hi,add_apply,ih]

variable [Fintype J]

theorem FieldBasis.constants (hx : FieldBasis ι x) (D : J → Relative ι)
    (hd : ∀ i j, (D i).val (x j) = if j = i then x j else 0)
    (z : P) (hz : ∀ j, (D j).val z = 0) :
    ∃ p : Polynomial K, p ≠ 0 ∧ p.eval₂ ι z = 0 := by
  apply algebraic_of_constant
  intro δ
  let E := ∑ i, (δ.val (x i) / x i) • (D i).val
  have e (y : P) : E y = ∑ i, (δ.val (x i) / x i) * (D i).val y := by
    unfold E
    rw [sum_deriv]
    simp only [smul_apply,smul_eq_mul]
  have e0 (a : K) : (δ.val - E) (ι a) = 0 := by
    simp [e,δ.property,fun i => (D i).property]
  have ex (j : J) : (δ.val - E) (x j) = 0 := by
    let _ := ι.toAlgebra
    have hx' : IsTranscendenceBasis K x := hx
    have hne := (hx'.1.transcendental j).ne_zero
    simp [e,hd,hne]
  have hh := hx.ext_zero ⟨δ.val-E,e0⟩ ex z
  change (δ.val - E) z = 0 at hh
  simpa [sub_apply,e,hz] using hh

/-- Dᵢ(xⱼ) = δᵢⱼ xⱼ, and the selected derivative rows of the
normalized coordinates form a nonsingular matrix. -/
def LogFrame {b : ℕ} (ι : K →+* P) (x : J → P) (u : Fin b → P) : Prop :=
  ∃ D : J → Relative ι,
    (∀ i j, (D i).val (x j) = if j = i then x j else 0) ∧
    ∃ w : Fin b → List J, (∀ i, (w i).length ≤ i.val) ∧
      (Matrix.of (Differential.row (fun j => (D j).val) u ∘ w)).det ≠ 0

theorem FieldBasis.logFrame {b : ℕ} {u : Fin b → P} (hx : FieldBasis ι x)
    (hu : IndependentOver ι u) : LogFrame ι x u := by
  choose D hd using fun i => hx.derivation (fun j => if j = i then x j else 0)
  exact ⟨D,hd,hu.wronskian (fun j => (D j).val) (hx.constants D hd)⟩

namespace ArrayData
attribute [local instance] prime_locus
variable {b t k : ℕ} (A : ArrayData b) {s : Finset (Fin b)}

/-- The precise logarithmic frame from the chosen coordinate ratios,
on every generic fiber after stabilization. -/
theorem logarithmic_wronskian (hs : Stable A.locus t s) (hk : t ≤ k) :
    LogFrame (A.includeBase k) (fun j : s =>
      A.generic (k+1) (lastVar A.locus k j.val)) (A.genericPoint k) := by
  let alg : Algebra ℚ (A.FunctionField (k+1)) := inferInstance
  have : CharZero (A.FunctionField (k+1)) :=
    charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  let _ : Algebra ℚ (A.FunctionField (k+1)) := alg
  exact (A.field_basis hs hk).logFrame (A.independent_generic k)

end ArrayData
end Erdos52.Geometry
