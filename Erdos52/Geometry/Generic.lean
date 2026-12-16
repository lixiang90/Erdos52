module

public import Erdos52.Geometry.Dimension
public import Erdos52.Geometry.FiniteConjugates
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.RingTheory.Localization.FractionRing

/-! Function fields of the actual tuple loci. Increasing projections give
embeddings into a common ultrapower of the rationals. For the extensions
of a fixed prefix these embeddings agree on the prefix function field. -/
@[expose] public noncomputable section
namespace Erdos52.Geometry
open Filter Finset
open scoped Classical
variable {b k l m : ℕ}

theorem Tower.step_injective {I : Ideals b} (h : Tower I) (k : ℕ) :
    Function.Injective (h.step k) := by
  rw [RingHom.injective_iff_ker_eq_bot,eq_bot_iff]
  intro x hx
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    ((h.restrict _ Fin.strictMono_castSucc p).mp (Ideal.Quotient.eq_zero_iff_mem.mp hx))

namespace ArrayData
variable (A : ArrayData b)
attribute [local instance] prime_locus

abbrev FunctionField (k : ℕ) := FractionRing (Coord A.locus k)
abbrev Ultra (k : ℕ) := Germ (A.samples k).toFilter ℚ

def generic (k : ℕ) : Coord A.locus k →+* A.FunctionField k := algebraMap _ _

def includeBase (k : ℕ) : A.FunctionField k →+* A.FunctionField (k+1) :=
  IsFractionRing.lift (g := (A.generic (k+1)).comp (A.tower.step k))
    ((IsFractionRing.injective (Coord A.locus (k+1)) (A.FunctionField (k+1))).comp (A.tower.step_injective k))

theorem includeBase_generic (x : Coord A.locus k) :
    A.includeBase k (A.generic k x) = A.generic (k+1) (A.tower.step k x) :=
  IsFractionRing.lift_algebraMap _ _

def sampleHom (e : Fin l → Fin k) : Test b l →+* A.Ultra k :=
  (Germ.coeRingHom (A.samples k).toFilter).comp
    (RingHom.pi (f := fun _ => ℚ) fun w : Sample b k => evaluate (w.2 ∘ e))

theorem sampleHom_zero {e : Fin l → Fin k} (he : StrictMono e) (p : Test b l) :
    A.sampleHom e p = 0 ↔ p ∈ A.locus l := by
  change ((fun w : Sample b k => evaluate (w.2 ∘ e) p) : A.Ultra k) =
    ((fun _ : Sample b k => (0 : ℚ)) : A.Ultra k) ↔ _
  rw [Germ.coe_eq,A.mem_locus]
  exact A.samples_project _ he (fun w => evaluate w.2 p = 0)

def coordHom (e : Fin l → Fin k) (he : StrictMono e) :
    Coord A.locus l →+* A.Ultra k :=
  Ideal.Quotient.lift _ (A.sampleHom e) (fun p hp => (A.sampleHom_zero he p).mpr hp)

theorem coordHom_inj (e : Fin l → Fin k) (he : StrictMono e) :
    Function.Injective (A.coordHom e he) := by
  rw [RingHom.injective_iff_ker_eq_bot,eq_bot_iff]
  intro x hx
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((A.sampleHom_zero he p).mp hx)

def embedTail (k m : ℕ) (j : Fin m) : A.FunctionField (k+1) →+* A.Ultra (k+m) :=
  IsFractionRing.lift (A.coordHom_inj _ (extendIndex_strict j))

theorem embedTail_generic (j : Fin m) (p : Test b (k+1)) :
    A.embedTail k m j (A.generic (k+1) (Ideal.Quotient.mk _ p)) =
      A.sampleHom (extendIndex j) p :=
  IsFractionRing.lift_algebraMap _ _

theorem embedTail_base (k m : ℕ) (i j : Fin m) :
    (A.embedTail k m i).comp (A.includeBase k) =
      (A.embedTail k m j).comp (A.includeBase k) := by
  apply IsFractionRing.ringHom_ext (A := Coord A.locus k)
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change A.embedTail k m i (A.includeBase k (A.generic k (Ideal.Quotient.mk _ p))) =
    A.embedTail k m j (A.includeBase k (A.generic k (Ideal.Quotient.mk _ p)))
  rw [includeBase_generic]
  change A.embedTail k m i (A.generic (k+1) (Ideal.Quotient.mk _ (prefixHom b k p))) =
    A.embedTail k m j (A.generic (k+1) (Ideal.Quotient.mk _ (prefixHom b k p)))
  rw [embedTail_generic,embedTail_generic]
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro w
  change evaluate (w.2 ∘ extendIndex i) (prefixHom b k p) =
    evaluate (w.2 ∘ extendIndex j) (prefixHom b k p)
  simp only [evaluate,prefixHom,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    MvPolynomial.eval_rename]
  congr 2
  funext a
  simp [chart,extendIndex]

/-- The b free linear coordinates on the sum hyperplane, using the
normalization with u₀ = -1. The omitted coordinate is the last one. -/
def genericPoint (k : ℕ) (i : Fin b) : A.FunctionField (k+1) :=
  Fin.cases (motive := fun _ => A.FunctionField (k+1)) (-1)
    (fun j => A.generic (k+1) (lastVar A.locus k j)) i.castSucc

def normalized (z : Point b) (i : Fin b) : ℚ :=
  -(z i.castSucc : ℚ) / (z 0 : ℚ)

theorem embedTail_point (k : ℕ) (j : Fin m) (i : Fin b) :
    A.embedTail k m j (A.genericPoint k i) =
      Germ.coeRingHom (A.samples (k+m)).toFilter
        (fun w => normalized (w.2 (j.natAdd k)) i) := by
  let v (a : Fin (b+1)) := Fin.cases (motive := fun _ => A.FunctionField (k+1)) (-1)
    (fun l => A.generic (k+1) (lastVar A.locus k l)) a
  suffices ∀ a : Fin (b+1), A.embedTail k m j (v a) =
      Germ.coeRingHom (A.samples (k+m)).toFilter (fun w =>
        -(w.2 (j.natAdd k) a : ℚ) / (w.2 (j.natAdd k) 0 : ℚ)) from this i.castSucc
  intro a
  refine Fin.cases ?_ (fun l => ?_) a
  · simp only [v,Fin.cases_zero,map_neg,map_one]
    apply Germ.coe_eq.mpr
    filter_upwards [A.samples_ordered (k+m)] with w hw
    have hz : (w.2 (j.natAdd k) 0 : ℚ) ≠ 0 := by
      exact_mod_cast (A.valid _ _ (hw.1 (j.natAdd k))).2.1 0
    exact (show -(w.2 (j.natAdd k) 0 : ℚ) / (w.2 (j.natAdd k) 0 : ℚ) = -1 by
      rw [neg_div,div_self hz]).symm
  · simp only [v,Fin.cases_succ,lastVar,embedTail_generic]
    apply Germ.coe_eq.mpr
    apply Eventually.of_forall
    intro w
    simp [evaluate,chart,extendIndex]

end ArrayData
end Erdos52.Geometry
