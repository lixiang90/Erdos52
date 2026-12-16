module

public import Erdos52.Geometry.Prepared
public import Erdos52.Geometry.Tuples

/-! Interface for the unresolved birational construction. The remaining
input has no dependence on the array, the prime budget, or the cutoff.
One principal open for each exceptional locus suffices. -/
@[expose] public noncomputable section
namespace Erdos52.Geometry
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical
attribute [local instance] FieldOfDefinition.num

variable {b t m : ℕ}

def tupleGap (t m : ℕ) (u : Fin (t+m) → Point b) : ℝ :=
  (∑ j : Fin m, height (u (j.natAdd t))) - ∑ i : Fin t, height (u (i.castAdd m))

/-- Data on a resolution for one length. The height formula is for
2M(K+D)-H+H_B, and each good boundary hit must be witnessed by a
coordinate in the tuple. The polynomial q may depend on the closed
exceptional locus Z. -/
structure OpenModel (I : Ideals b) (t m : ℕ) extends LogPair where
  bad : Finset ℕ
  error : ℝ
  overOpen : ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ → (D.support : Set X) ⊆ Z →
    ∃ q : Test b (t+m), q ∉ I (t+m) ∧
    ∀ u : Fin (t+m) → Point b, (∀ i, Valid (u i)) →
      I (t+m) ≤ RingHom.ker (evaluate u) → evaluate u q ≠ 0 →
      ∃ (x : AlgPt π) (P : FieldOfDefinition x),
        supp x.val ∉ Z ∧ Module.finrank ℚ P.F = 1 ∧
        |hL x - (scale b * hK x - tupleGap t m u)| ≤ error ∧
        ∀ w, Hit model D.support P.desc w → normIndex w ∈ bad ∨
          ((normIndex w).Prime ∧ ∃ i j, normIndex w ∣ (u i j).natAbs)

/-- Outstanding geometric premise, separate from Theorem A. -/
def ResolutionInput : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ I : Ideals b, Prepared I → ∃ t : ℕ,
    ∀ m : ℕ, 0 < m → Nonempty (OpenModel I t m)

def OpenModel.toTuple (A : ArrayData b) (T : OpenModel A.locus t m) :
    TupleModel A t m where
  toLogPair := T.toLogPair
  bad := T.bad
  error := T.error
  lift := by
    intro Z hZ hn hd r
    obtain ⟨q,hq,hopen⟩ := T.overOpen Z hZ hn hd
    obtain ⟨w,hr,ho,hm,hne⟩ := A.realize r q hq
    obtain ⟨x,P,hx,hP,he,hh⟩ := hopen w.2 (fun i => A.valid _ _ (ho.1 i)) hm hne
    refine ⟨w.1,hr,A.block w ho,x,P,hx,hP,he,?_⟩
    intro v hv
    rcases hh v hv with h|⟨hp,i,j,hij⟩
    · exact Or.inl h
    · exact Or.inr ⟨hp,w.2 i,ho.1 i,j,hij⟩

theorem tuple_construction (h : ResolutionInput) : TupleConstruction := by
  intro b hb A
  obtain ⟨t,ht⟩ := h b hb A.locus (A.prepared hb)
  refine ⟨t,fun m hm => ?_⟩
  obtain ⟨T⟩ := ht m hm
  exact ⟨T.toTuple A⟩

theorem of_theorem_A (a : TruncatedHeightInequality) (h : ResolutionInput) : HypothesisG :=
  hypothesisG_of_vojta a (tuple_construction h)

end Erdos52.Geometry
