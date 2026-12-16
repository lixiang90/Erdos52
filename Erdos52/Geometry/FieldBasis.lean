module

public import Erdos52.Geometry.Generic
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.Localization.Integral

/-! Transfer the chosen relative coordinate basis to the fraction fields. -/
@[expose] public noncomputable section
namespace Erdos52.Geometry
open scoped nonZeroDivisors

theorem fraction_basis {R S K P J : Type} [CommRing R] [CommRing S] [Field K] [Field P]
    [IsDomain R] [IsDomain S] [Algebra R S] [Algebra R K] [Algebra S P] [Algebra K P]
    [IsFractionRing R K] [IsFractionRing S P] [Finite J] {x : J → S}
    (he : ∀ r, algebraMap K P (algebraMap R K r) = algebraMap S P (algebraMap R S r))
    (hx : IsTranscendenceBasis R x) :
    IsTranscendenceBasis K (fun j => algebraMap S P (x j)) := by
  let _ := ((algebraMap S P).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S P :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := S) (A := P) (fun _ => rfl)
  have : IsScalarTower R K P :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := K) (A := P) (fun r => (he r).symm)
  have : Algebra.IsAlgebraic R K := IsLocalization.isAlgebraic K (nonZeroDivisors R)
  have : Algebra.IsAlgebraic S P := IsLocalization.isAlgebraic P (nonZeroDivisors S)
  have : FaithfulSMul R S :=
    (faithfulSMul_iff_algebraMap_injective R S).mpr hx.1.algebraMap_injective
  have : FaithfulSMul R K :=
    (faithfulSMul_iff_algebraMap_injective R K).mpr (IsFractionRing.injective _ _)
  have : FaithfulSMul S P :=
    (faithfulSMul_iff_algebraMap_injective S P).mpr (IsFractionRing.injective _ _)
  have h : AlgebraicIndependent R (fun j => algebraMap S P (x j)) :=
    hx.1.map (f := IsScalarTower.toAlgHom R S P) (IsFractionRing.injective S P).injOn
  apply (h.extendScalars K).isTranscendenceBasis_of_trdeg_le_of_finite
  have ht := (trdeg_add_eq R K (A := P)).trans (trdeg_add_eq R S (A := P)).symm
  rw [trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic R K),
    trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic S P),zero_add,add_zero] at ht
  exact ht.le.trans hx.cardinalMk_eq_trdeg.symm.le

def FieldBasis {K P J : Type} [Field K] [Field P] (ι : K →+* P) (x : J → P) : Prop :=
  let _ := ι.toAlgebra
  IsTranscendenceBasis K x

namespace ArrayData
attribute [local instance] prime_locus
variable {b t k : ℕ} (A : ArrayData b) {s : Finset (Fin b)}

theorem field_basis (hs : Stable A.locus t s) (hk : t ≤ k) :
    FieldBasis (A.includeBase k) (fun j : s =>
      A.generic (k+1) (lastVar A.locus k j.val)) := by
  let _ := (A.tower.step k).toAlgebra
  let _ := (A.includeBase k).toAlgebra
  exact fraction_basis (K := A.FunctionField k) (P := A.FunctionField (k+1))
    (R := Coord A.locus k) (S := Coord A.locus (k+1)) (A.includeBase_generic)
    (hs.basis A.tower rfl hk)

end ArrayData
end Erdos52.Geometry
