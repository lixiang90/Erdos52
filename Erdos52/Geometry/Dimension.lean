module

public import Erdos52.Geometry.Stabilization
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! The algebraic dimension of the tuple loci grows linearly after the
prefix. A maximal free coordinate set gives a relative transcendence
basis. Use the tower formula in the quotient coordinate rings. -/
@[expose] public noncomputable section
namespace Erdos52.Geometry
open Finset MvPolynomial
open scoped Classical
variable {b k t : ℕ} {I : Ideals b} {s : Finset (Fin b)}

abbrev Coord (I : Ideals b) (k : ℕ) := Test b k ⧸ I k

def lastVar (I : Ideals b) (k : ℕ) (j : Fin b) : Coord I (k+1) :=
  Ideal.Quotient.mk _ (X (Fin.last k,j))

def Tower.step (h : Tower I) (k : ℕ) : Coord I k →+* Coord I (k+1) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (I (k+1))).comp (prefixHom b k))
    (fun p hp => Ideal.Quotient.eq_zero_iff_mem.mpr
      ((h.restrict Fin.castSucc Fin.strictMono_castSucc p).mpr hp))

section Extension
variable [Algebra (Coord I k) (Coord I (k+1))]

theorem mark_aeval (h : Tower I) (ha : algebraMap (Coord I k) (Coord I (k+1)) = h.step k)
    (f : MvPolynomial s (Test b k)) :
    aeval (R := Coord I k) (fun j : s => lastVar I k j.val)
      (MvPolynomial.map (Ideal.Quotient.mk (I k)) f) =
        Ideal.Quotient.mk _ (mark k s f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C,aeval_C,ha,mark,eval₂Hom_C]
    rfl
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p j hp =>
    rw [map_mul,map_mul,hp,MvPolynomial.map_X,aeval_X,map_mul,map_mul]
    rw [mark,eval₂Hom_X']
    rfl

theorem free_iff (h : Tower I) (ha : algebraMap (Coord I k) (Coord I (k+1)) = h.step k)
    (s : Finset (Fin b)) :
    FreeAt I k s ↔ AlgebraicIndepOn (Coord I k) (lastVar I k) (s : Set (Fin b)) := by
  change FreeAt I k s ↔ AlgebraicIndependent (Coord I k) (fun j : s => lastVar I k j.val)
  rw [algebraicIndependent_iff]
  constructor
  · intro hs P hP
    obtain ⟨f,rfl⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective P
    rw [mark_aeval h ha,Ideal.Quotient.eq_zero_iff_mem] at hP
    apply MvPolynomial.ext
    intro d
    rw [MvPolynomial.coeff_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hs f hP d)
  · intro hs f hf d
    have he := hs (MvPolynomial.map (Ideal.Quotient.mk (I k)) f)
      (by rw [mark_aeval h ha]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hf)
    rw [← Ideal.Quotient.eq_zero_iff_mem,← MvPolynomial.coeff_map,he]
    rfl

theorem Stable.basis (hs : Stable I t s) (h : Tower I)
    (ha : algebraMap (Coord I k) (Coord I (k+1)) = h.step k) (hk : t ≤ k) :
    IsTranscendenceBasis (Coord I k) (fun j : s => lastVar I k j.val) := by
  have := h.prime k
  have := h.prime (k+1)
  have hi := (free_iff h ha s).mp (hs.free k hk)
  apply (AlgebraicIndependent.isTranscendenceBasis_iff_isAlgebraic hi).mpr
  let B := Algebra.adjoin (Coord I k) (lastVar I k '' (s : Set (Fin b)))
  have halg (y : Coord I (k+1)) (hy : y ∈ B) : IsAlgebraic B y :=
    isAlgebraic_algebraMap (A := Coord I (k+1)) (⟨y,hy⟩ : B)
  have hlast (j : Fin b) : IsAlgebraic B (lastVar I k j) := by
    by_cases hj : j ∈ s
    · exact halg _ (Algebra.subset_adjoin ⟨j,hj,rfl⟩)
    by_contra ht
    have h' : AlgebraicIndepOn (Coord I k) (lastVar I k)
        (↑(insert j s) : Set (Fin b)) := by
      rw [coe_insert]
      exact hi.insert ht
    have hcard := hs.maximal k hk _ ((free_iff h ha _).mpr h')
    rw [card_insert_of_notMem hj] at hcard
    omega
  have hbase (p : Test b k) :
      IsAlgebraic B (Ideal.Quotient.mk (I (k+1)) (prefixHom b k p)) := by
    apply halg
    have hp := B.algebraMap_mem (Ideal.Quotient.mk (I k) p)
    rw [ha] at hp
    exact hp
  constructor
  intro y
  change IsAlgebraic (Algebra.adjoin (Coord I k)
    (Set.range (fun j : (s : Set (Fin b)) => lastVar I k j.val))) y
  rw [← Set.image_eq_range (lastVar I k) (s : Set (Fin b))]
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hC : prefixHom b k (C a) = C a := by simp [prefixHom]
    rw [← hC]
    exact hbase _
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p n hp =>
    rw [map_mul]
    apply hp.mul
    obtain ⟨i,j⟩ := n
    refine Fin.lastCases (hlast j) (fun l => ?_) i
    have hx : prefixHom b k (X (l,j)) = X (l.castSucc,j) := by simp [prefixHom]
    rw [← hx]
    exact hbase _

end Extension

def dimension (I : Ideals b) (k : ℕ) := Algebra.trdeg ℚ (Coord I k)

theorem Stable.increment (hs : Stable I t s) (h : Tower I) (hk : t ≤ k) :
    dimension I (k+1) = dimension I k + s.card := by
  have := h.prime k
  have := h.prime (k+1)
  let _ := (h.step k).toAlgebra
  have hB := hs.basis h rfl hk
  have := (faithfulSMul_iff_algebraMap_injective _ _).mpr hB.1.algebraMap_injective
  have : IsScalarTower ℚ (Coord I k) (Coord I (k+1)) :=
    IsScalarTower.of_algebraMap_eq (R := ℚ) (S := Coord I k) (A := Coord I (k+1))
      (fun r => DFunLike.congr_fun
      (Subsingleton.elim (algebraMap ℚ (Coord I (k+1)))
        ((algebraMap (Coord I k) (Coord I (k+1))).comp (algebraMap ℚ (Coord I k)))) r)
  unfold dimension
  rw [← trdeg_add_eq ℚ (Coord I k),← hB.cardinalMk_eq_trdeg,Cardinal.mk_fintype,
    Fintype.card_coe]

/-- Exact linear growth over the fixed prefix, for every tail length. -/
theorem Stable.growth (hs : Stable I t s) (h : Tower I) (m : ℕ) :
    dimension I (t+m) = dimension I t + (m : Cardinal) * s.card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc,hs.increment h (Nat.le_add_right t m),ih,Nat.cast_succ,
      add_mul,one_mul,add_assoc]

end Erdos52.Geometry
