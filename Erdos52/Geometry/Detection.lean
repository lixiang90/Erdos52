module

public import Erdos52.Geometry.Independence
public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-! In characteristic zero, relative derivations detect transcendence.
For a transcendental x, regard the field as an algebra over K[X].
Lift the identity to the dual numbers with X acting by x + ε. -/
@[expose] public noncomputable section
namespace Erdos52.Geometry
open TrivSqZeroExt
open scoped DualNumber nonZeroDivisors Classical

variable {K P : Type} [Field K] [Field P] [CharZero P]

theorem smooth_field_extension (K P : Type) [Field K] [Field P] [CharZero P]
    [Algebra K P] : Algebra.FormallySmooth K P := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K P
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

theorem smooth_injective (R : Type) [CommRing R] [IsDomain R] [Algebra R P]
    (hi : Function.Injective (algebraMap R P)) : Algebra.FormallySmooth R P := by
  let F := FractionRing R
  let _ := (IsFractionRing.lift (K := F) hi).toAlgebra
  have : IsScalarTower R F P := IsScalarTower.of_algebraMap_eq (R := R) (S := F) (A := P)
    (fun x => (IsFractionRing.lift_algebraMap hi x).symm)
  have : Algebra.FormallySmooth R F := .of_isLocalization (nonZeroDivisors R)
  have := smooth_field_extension F P
  exact Algebra.FormallySmooth.comp R F P

theorem dual_lift {R : Type} [CommRing R] [IsDomain R] (f : R →+* P) (hf : Function.Injective f)
    (g : R →+* P[ε]) (hg : ∀ r, fst (g r) = f r) :
    ∃ d : P →+* P[ε], (∀ z, fst (d z) = z) ∧ ∀ r, d (f r) = g r := by
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  have : Algebra.FormallySmooth R P := smooth_injective R hf
  let π : P[ε] →ₐ[R] P := { (fstHom P P P).toRingHom with commutes' := hg }
  have hπ : Function.Surjective π := fst_surjective
  have hnil : IsNilpotent (RingHom.ker π.toRingHom) := ⟨2,kerIdeal_sq P P⟩
  let d := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R P) π hπ hnil
  exact ⟨d.toRingHom,fun z => Algebra.FormallySmooth.liftOfSurjective_apply
    (AlgHom.id R P) π hπ hnil z,fun r => d.commutes r⟩

variable [Algebra ℚ P]

def Relative (ι : K →+* P) := {D : Derivation ℚ P P // ∀ a, D (ι a) = 0}

def derivation_of_dual (d : P →+* P[ε]) (hfst : ∀ z, fst (d z) = z) :
    Derivation ℚ P P := by
  let δ : P →+ P := {
    toFun := fun a => snd (d a)
    map_zero' := by simp
    map_add' := by intro a b; simp }
  let L : P →ₗ[ℚ] P := {
    toFun := δ
    map_add' := δ.map_add
    map_smul' := fun q z => map_rat_smul δ q z }
  have hδ (a b : P) : L (a*b) = a • L b + b • L a := by
    change snd (d (a*b)) = a * snd (d b) + b * snd (d a)
    rw [map_mul,DualNumber.snd_mul,hfst,hfst,mul_comm (snd (d a))]
  exact Derivation.mk' L hδ

theorem detect (ι : K →+* P) (x : P) (ht : ∀ p : Polynomial K,
    p ≠ 0 → p.eval₂ ι x ≠ 0) : ∃ D : Relative ι, D.val x = 1 := by
  let _ := ι.toAlgebra
  let f := (Polynomial.aeval (R := K) x).toRingHom
  let g := (Polynomial.aeval (R := K) (inl x + ε : P[ε])).toRingHom
  have hi : Function.Injective f := by
    apply (transcendental_iff_injective (R := K) (x := x)).mp
    rintro ⟨p,hp,he⟩
    exact ht p hp he
  have hfg : (fstHom P P P).toRingHom.comp g = f := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [f,g,TrivSqZeroExt.algebraMap_eq_inl']
    · simp [f,g]
  obtain ⟨d,hfst,hval⟩ := dual_lift f hi g (fun r => DFunLike.congr_fun hfg r)
  refine ⟨⟨derivation_of_dual d hfst,?_⟩,?_⟩
  · intro a
    change snd (d (ι a)) = 0
    have h := hval (Polynomial.C a)
    simp only [f,g,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Polynomial.aeval_C,
      TrivSqZeroExt.algebraMap_eq_inl'] at h
    exact congrArg snd h
  · change snd (d x) = 1
    have h := hval Polynomial.X
    simp only [f,g,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Polynomial.aeval_X] at h
    rw [h,snd_add,snd_inl,zero_add,DualNumber.snd_eps]

theorem algebraic_of_constant (ι : K →+* P) (x : P)
    (h : ∀ D : Relative ι, D.val x = 0) :
    ∃ p : Polynomial K, p ≠ 0 ∧ p.eval₂ ι x = 0 := by
  by_contra! hn
  obtain ⟨D,hD⟩ := detect ι x hn
  exact one_ne_zero (hD.symm.trans (h D))

namespace ArrayData
attribute [local instance] prime_locus
variable {b : ℕ} (A : ArrayData b)

/-- A nonvanishing generalized Wronskian on the actual generic fiber.
The rows use derivations vanishing on the prefix field. No choice
of differential lattice on a model is asserted. -/
theorem relative_wronskian (k : ℕ) :
    ∃ w : Fin b → List (Relative (A.includeBase k)),
      (∀ i, (w i).length ≤ i.val) ∧
      (Matrix.of (Differential.row (fun D : Relative (A.includeBase k) => D.val)
        (A.genericPoint k) ∘ w)).det ≠ 0 := by
  let alg : Algebra ℚ (A.FunctionField (k+1)) := inferInstance
  have : CharZero (A.FunctionField (k+1)) :=
    charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  let _ : Algebra ℚ (A.FunctionField (k+1)) := alg
  exact A.generic_wronskian k (fun D : Relative (A.includeBase k) => D.val)
    (algebraic_of_constant (A.includeBase k))

end ArrayData
end Erdos52.Geometry
