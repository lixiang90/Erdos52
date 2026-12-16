module

public import Erdos52.Geometry.Amplify
public import Erdos52.Geometry.Counting

/-! The exact geometric input left open is the construction of the tuple
models below. The deduction from Theorem A and these data to G is checked. -/
@[expose] public noncomputable section

namespace Erdos52.Geometry
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical
attribute [local instance] FieldOfDefinition.num

variable {b : ℕ} {A : ArrayData b} {t m : ℕ}

def Vanishes (R : Finset (Point b)) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ v ∈ R, ∃ i, p ∣ (v i).natAbs

theorem Vanishes.mem {n p : ℕ} (h : Vanishes (A.row n) p) :
    p ∈ support (A.row n) := by
  obtain ⟨hp,v,hv,i,hi⟩ := h
  refine Finset.mem_biUnion.mpr ⟨v,hv,Nat.mem_primeFactors.mpr ⟨hp,?_,?_⟩⟩
  · exact dvd_trans hi (Finset.dvd_prod_of_mem (fun j => (v j).natAbs) (Finset.mem_univ i))
  · exact (Finset.prod_pos fun j _ => Int.natAbs_pos.mpr ((A.valid n v hv).2.1 j)).ne'

/-- Fixed geometric data for one tuple length. -/
structure LogPair where
  X : Scheme.{0}
  π : X ⟶ sp ℚ
  smooth : Smooth π
  proper : IsProper π
  integral : IsIntegral X
  D : X.IdealSheafData
  nc : HasNormalCrossings D
  L : X.Modules
  line : IsLine L
  big : Big π L
  model : CountingModel π
  hK : AlgPt π → ℝ
  hL : AlgPt π → ℝ
  weilK : Weil (logCanonicalBundle π D) hK
  weilL : Weil L hL

/-- What must still be constructed by the geometric argument. The two
estimates concern separate data: comparison of Weil heights for
2M(K+D)-H+H_B and the reduction of a point at one good place.
There is no upper bound on the log-canonical height here. -/
structure TupleModel (A : ArrayData b) (t m : ℕ) extends LogPair where
  bad : Finset ℕ
  error : ℝ
  lift : ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ → (D.support : Set X) ⊆ Z →
    ∀ k : ℕ, ∃ (n : ℕ) (_ : k ≤ n) (u : Block A t m n)
        (x : AlgPt π) (P : FieldOfDefinition x),
      supp x.val ∉ Z ∧ Module.finrank ℚ P.F = 1 ∧
      |hL x - (scale b * hK x - u.gap)| ≤ error ∧
      ∀ w, Hit model D.support P.desc w → normIndex w ∈ bad ∨ Vanishes (A.row n) (normIndex w)

def TupleConstruction : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ A : ArrayData b, ∃ t : ℕ,
    ∀ m : ℕ, 0 < m → Nonempty (TupleModel A t m)

theorem cancel_heights {s c k l d g B : ℝ} (hs : 0 < s)
    (ha : k ≤ d + (1 / s) * l + c)
    (hl : |l - (s * k - g)| ≤ B) :
    g ≤ s * (d + c) + B := by
  rw [one_div, inv_mul_eq_div] at ha
  have hh : k - (d + c) ≤ l / s := by linarith
  have := (le_div_iff₀ hs).mp hh
  linarith only [this,(abs_le.mp hl).2]

theorem TupleModel.estimate (a : TruncatedHeightInequality) (hb : 2 ≤ b)
    (T : TupleModel A t m) : TupleEstimate A t m := by
  let _ := T.smooth
  let _ := T.proper
  let _ := T.integral
  have hs := scale_pos hb
  obtain ⟨Z,hZ,hp,hd,hw⟩ := a T.X T.π T.D T.nc T.L T.line T.big T.model 1
    le_rfl (1 / scale b) (one_div_pos.mpr hs)
  obtain ⟨C,hC⟩ := hw T.hK T.hL T.weilK T.weilL
  refine ⟨scale b * (weight T.bad + C) + T.error, ?_⟩
  intro k
  obtain ⟨n,hn,u,x,P,out,deg,he,hit⟩ := T.lift Z hZ hp hd k
  refine ⟨n,hn,u,?_⟩
  have hA := hC x P out deg.le
  rw [discr_zero P.F deg, zero_add] at hA
  have hc := count_le_weight T.model T.D.support P.desc deg
    (T.bad ∪ support (A.row n)) (fun w h =>
      Finset.mem_union.mpr ((hit w h).imp_right (fun hv => Vanishes.mem hv)))
  have hcount := hc.trans (weight_union_le _ _)
  have h1 := cancel_heights hs hA he
  linarith only [h1,mul_le_mul_of_nonneg_left hcount hs.le]

theorem hypothesisG_of_vojta (a : TruncatedHeightInequality)
    (construct : TupleConstruction) : HypothesisG := by
  apply amplify
  intro b hb A
  obtain ⟨t,ht⟩ := construct b hb A
  refine ⟨t,fun m hm => ?_⟩
  obtain ⟨T⟩ := ht m hm
  exact T.estimate a hb

end Erdos52.Geometry
