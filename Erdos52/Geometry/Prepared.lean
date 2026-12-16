module

public import Erdos52.Geometry.LogFrame

/-! Algebraic data supplied to the construction of the log pair. All
statements concern just the tower of ideals and its function fields. -/
@[expose] public noncomputable section
namespace Erdos52.Geometry
variable {b : ℕ}

def Tower.FiberRank {I : Ideals b} (h : Tower I) (t : ℕ) (s : Finset (Fin b)) : Prop :=
  let _ := h.prime t
  let _ := h.prime (t+1)
  let K := FractionRing (Coord I t)
  let P := FractionRing (Coord I (t+1))
  let u : Fin b → P := fun i => Fin.cases (motive := fun _ => P) (-1)
    (fun j => algebraMap (Coord I (t+1)) P (lastVar I t j)) i.castSucc
  let x : s → P := fun j => algebraMap (Coord I (t+1)) P (lastVar I t j.val)
  ∃ ι : K →+* P,
    (∀ x, ι (algebraMap (Coord I t) K x) =
      algebraMap (Coord I (t+1)) P (h.step t x)) ∧
    IndependentOver ι u ∧ FieldBasis ι x ∧ LogFrame ι x u

structure Prepared (I : Ideals b) : Prop extends Tower I where
  growth : ∃ t s, Stable I t s ∧
    (∀ m : ℕ, dimension I (t+m) = dimension I t + (m : Cardinal) * s.card) ∧
    ∀ k, t ≤ k → toTower.FiberRank k s

theorem ArrayData.prepared (A : ArrayData b) (hb : 2 ≤ b) : Prepared A.locus := by
  obtain ⟨t,s,hs⟩ := A.tower.stable hb
  refine ⟨A.tower,t,s,hs,hs.growth A.tower,?_⟩
  intro k hk
  exact ⟨A.includeBase k,A.includeBase_generic,A.independent_generic k,
    A.field_basis hs hk,A.logarithmic_wronskian hs hk⟩

end Erdos52.Geometry
