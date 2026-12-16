module

public import Erdos52.Integer
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval

/-! Primitive coordinates for Hypothesis G. The final coordinate is redundant
on the zero-sum hyperplane. We use the other b coordinates to test independence. -/
@[expose] public noncomputable section

namespace Erdos52.Geometry
open Finset

abbrev Point (b : ℕ) := Fin (b + 1) → ℤ

variable {b : ℕ}

def Valid (v : Point b) : Prop :=
  (∑ i, v i) = 0 ∧ (∀ i, v i ≠ 0) ∧ v 0 < 0 ∧
  ∀ p : ℕ, p.Prime → ∃ i, ¬ p ∣ (v i).natAbs

def dot (a : Fin b → ℚ) (v : Point b) : ℚ :=
  ∑ i, a i * (v i.castSucc : ℚ)

/-- Every subset of at most b representatives is linearly independent. -/
def General (R : Finset (Point b)) : Prop :=
  ∀ S ⊆ R, S.card ≤ b → ∀ c : Point b → ℚ,
    (∀ i : Fin b, ∑ v ∈ S, c v * (v i.castSucc : ℚ) = 0) → ∀ v ∈ S, c v = 0

theorem General.subset {S R : Finset (Point b)} (h : General R) (sub : S ⊆ R) :
    General S := fun T ht => h T (ht.trans sub)

def size (v : Point b) := univ.sup (fun i => (v i).natAbs)
def height (v : Point b) := Real.log (size v : ℝ)
def coordinateProduct (v : Point b) := ∏ i, (v i).natAbs
def primes (v : Point b) := (coordinateProduct v).primeFactors
def weight (J : Finset ℕ) := ∑ p ∈ J, Real.log (p : ℝ)
def support (R : Finset (Point b)) := R.biUnion primes

theorem weight_mono {J J' : Finset ℕ} (h : J ⊆ J') : weight J ≤ weight J' := by
  apply sum_le_sum_of_subset_of_nonneg h
  intro p _ _
  rcases Nat.eq_zero_or_pos p with hp|hp
  · simp [hp]
  · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ p from hp))

theorem support_mono {S R : Finset (Point b)} (h : S ⊆ R) : support S ⊆ support R := by
  intro p hp
  obtain ⟨v,hv,hm⟩ := mem_biUnion.mp hp
  exact mem_biUnion.mpr ⟨v,h hv,hm⟩

theorem coord_le (v : Point b) (i : Fin (b+1)) : (v i).natAbs ≤ size v :=
  le_sup (f := fun j => (v j).natAbs) (mem_univ i)

theorem size_pos {v : Point b} (hv : Valid v) : 0 < size v :=
  lt_of_lt_of_le (Int.natAbs_pos.mpr (hv.2.1 0)) (coord_le v 0)

theorem height_nonneg {v : Point b} (hv : Valid v) : 0 ≤ height v :=
  Real.log_nonneg (by exact_mod_cast (show 1 ≤ size v from size_pos hv))

theorem prime_weight_bound {v : Point b} (hv : Valid v) :
    weight (primes v) ≤ (↑b + 1 : ℝ) * height v := by
  have hp (p : ℕ) (h : p ∈ primes v) : 0 < p := (Nat.mem_primeFactors.mp h).1.pos
  have hprod : 0 < coordinateProduct v :=
    prod_pos fun i _ => Int.natAbs_pos.mpr (hv.2.1 i)
  have hn : ∏ p ∈ primes v, p ≤ (size v) ^ (b+1) := calc
    _ ≤ coordinateProduct v := Nat.le_of_dvd hprod (Nat.prod_primeFactors_dvd _)
    _ ≤ ∏ _i : Fin (b+1), size v := prod_le_prod (fun i _ => coord_le v i)
    _ = _ := by simp
  have hl : (∏ p ∈ primes v, (p : ℝ)) ≤ (size v : ℝ) ^ (b+1) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hn
  have hp' (p : ℕ) (h : p ∈ primes v) : 0 < (p : ℝ) := by exact_mod_cast hp p h
  have H := Real.log_le_log (prod_pos hp') hl
  rw [Real.log_prod (fun p h => (hp' p h).ne'), Real.log_pow] at H
  simpa only [weight, height, Nat.cast_succ] using H

/-- Elementary Northcott over the primitive integral chart. -/
theorem bounded_height (b : ℕ) (B : ℝ) :
    ∃ low : Finset (Point b), ∀ v, Valid v → height v ≤ B → v ∈ low := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp B)
  refine ⟨Fintype.piFinset (fun _ : Fin (b+1) => Icc (-(n : ℤ)) n), ?_⟩
  intro v hv h
  have hs : (size v : ℝ) ≤ n :=
    ((Real.log_le_iff_le_exp (by exact_mod_cast size_pos hv : (0:ℝ) < size v)).mp h).trans hn.le
  have hs' : size v ≤ n := by exact_mod_cast hs
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := (coord_le v i).trans hs'
  exact mem_Icc.mpr (by omega)

def HypothesisG : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ L : ℝ, 0 ≤ L → ∃ B : ℕ, ∀ R : Finset (Point b),
    (∀ v ∈ R, Valid v) → General R →
    (∀ v ∈ R, weight (support R) ≤ L * (1 + height v)) → R.card ≤ B

/-- The array used before selecting a generic tuple. No radical or
exceptional-set condition is built into the definition. -/
structure ArrayData (b : ℕ) where
  row : ℕ → Finset (Point b)
  valid : ∀ n, ∀ v ∈ row n, Valid v
  general : ∀ n, General (row n)
  large : ∀ n, n < (row n).card
  high : ∀ n, ∀ v ∈ row n, (n : ℝ) < height v

theorem array_of_failure (h : ¬ HypothesisG) :
    ∃ (b : ℕ) (_ : 2 ≤ b) (L : ℝ) (_ : 0 ≤ L) (A : ArrayData b),
      ∀ n, ∀ v ∈ A.row n, weight (support (A.row n)) ≤ L * (1 + height v) := by
  unfold HypothesisG at h
  push Not at h
  obtain ⟨b,hb,L,hL,h⟩ := h
  have aux (n : ℕ) : ∃ R : Finset (Point b),
      (∀ v ∈ R, Valid v) ∧ General R ∧ n < R.card ∧
      (∀ v ∈ R, (n : ℝ) < height v) ∧
      (∀ v ∈ R, weight (support R) ≤ L * (1 + height v)) := by
    obtain ⟨low,hl⟩ := bounded_height b n
    obtain ⟨R,hr,hg,hw,hn⟩ := h (n + low.card)
    have sub : R \ low ⊆ R := sdiff_subset
    refine ⟨R \ low, fun v hv => hr v (sub hv), hg.subset sub, ?_, ?_, ?_⟩
    · have hcard := card_le_card_sdiff_add_card (s := R) (t := low)
      omega
    · intro v hv
      exact lt_of_not_ge fun ht => (mem_sdiff.mp hv).2 (hl v (hr v (sub hv)) ht)
    · exact fun v hv => (weight_mono (support_mono sub)).trans (hw v (sub hv))
  choose R hr hg hn ht hw using aux
  exact ⟨b,hb,L,hL,⟨R,hr,hg,hn,ht⟩,hw⟩

end Erdos52.Geometry
