module

public import Erdos52.Entropy.Relations

/-! Clearing denominators and taking the smallest possible first coordinate
produces a primitive representative. Valuation differences survive scaling. -/
@[expose] public noncomputable section

namespace Erdos52.Geometry
open Finset
variable {b : ℕ}

theorem integral_multiple (u : Fin (b+1) → ℚ) :
    ∃ (v : Point b) (c : ℚ), c ≠ 0 ∧ ∀ i, (v i : ℚ) = c * u i := by
  let d := fun i => (u i).den
  let D := ∏ i, d i
  have hD : 0 < D := prod_pos fun i _ => (u i).den_pos
  refine ⟨fun i => (∏ j ∈ univ.erase i, d j : ℕ) * (u i).num, D,
    by exact_mod_cast hD.ne',?_⟩
  intro i
  have hi : (∏ j ∈ univ.erase i, d j) * d i = D := prod_erase_mul _ _ (mem_univ i)
  rw [← hi]
  push_cast
  have hn : (0:ℚ) < d i := by exact_mod_cast (u i).den_pos
  have he : ((u i).num : ℚ) = u i * (d i : ℚ) :=
    (div_eq_iff hn.ne').mp (Rat.num_div_den (u i))
  rw [he]
  ring

theorem primitive (u : Fin (b+1) → ℚ) (hu : ∀ i, u i ≠ 0) (hs : ∑ i, u i = 0) :
    ∃ (v : Point b) (c : ℚ), Valid v ∧ c ≠ 0 ∧ ∀ i, (v i : ℚ) = c * u i := by
  classical
  let P := fun n : ℕ => ∃ (v : Point b) (c : ℚ),
    (v 0).natAbs = n ∧ c ≠ 0 ∧ ∀ i, (v i : ℚ) = c * u i
  obtain ⟨w,d,hd,hw⟩ := integral_multiple u
  have he : ∃ n, P n := ⟨_,w,d,rfl,hd,hw⟩
  obtain ⟨v,c,hc0,hc,hv⟩ := Nat.find_spec he
  have hn (i) : v i ≠ 0 := by
    intro h
    exact mul_ne_zero hc (hu i) (by rw [← hv i,h,Int.cast_zero])
  have hsum : ∑ i, v i = 0 := by
    have h : ∑ i, (v i : ℚ) = 0 := by simp_rw [hv]; rw [← mul_sum,hs,mul_zero]
    exact_mod_cast h
  have hp (p : ℕ) (pr : p.Prime) : ∃ i, ¬p ∣ (v i).natAbs := by
    by_contra! h
    have hdv (i) : (p : ℤ) ∣ v i := Int.ofNat_dvd_left.mpr (h i)
    choose v' hv' using hdv
    have hn' : (p : ℚ) ≠ 0 := by exact_mod_cast pr.ne_zero
    have hh : P (v' 0).natAbs := by
      refine ⟨v',c/p,rfl,div_ne_zero hc hn',?_⟩
      intro i
      have hi := hv i
      rw [hv' i,Int.cast_mul,Int.cast_natCast] at hi
      rw [div_mul_eq_mul_div,← hi,mul_div_cancel_left₀ _ hn']
    have hmin := Nat.find_min' he hh
    rw [← hc0,hv' 0,Int.natAbs_mul,Int.natAbs_natCast] at hmin
    have h0 : v' 0 ≠ 0 := fun h => hn 0 (by rw [hv' 0,h,mul_zero])
    exact (lt_mul_of_one_lt_left (Int.natAbs_pos.mpr h0) pr.one_lt).not_ge hmin
  rcases (hn 0).lt_or_gt with h|h
  · exact ⟨v,c,⟨hsum,hn,h,hp⟩,hc,hv⟩
  · refine ⟨fun i => -v i,-c,⟨?_,?_,neg_neg_of_pos h,?_⟩,neg_ne_zero.mpr hc,?_⟩
    · simp [hsum]
    · exact fun i => neg_ne_zero.mpr (hn i)
    · simpa using hp
    · intro i
      simp [hv]

def diffVal (p : ℕ) (i j : Fin (b+1)) (u : Fin (b+1) → ℚ) : ℤ :=
  padicValRat p (u i) - padicValRat p (u j)

theorem query_scale {u : Fin (b+1) → ℚ} {v : Point b} {c : ℚ}
    (hc : c ≠ 0) (hu : ∀ i, u i ≠ 0) (h : ∀ i, (v i : ℚ) = c * u i)
    {p : ℕ} (hp : p.Prime) (i j : Fin (b+1)) :
    query p i j v = diffVal p i j u := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he (k : Fin (b+1)) : (multiplicity p (v k).natAbs : ℤ) =
      padicValRat p c + padicValRat p (u k) := by
    rw [← padicValRat.mul hc (hu k),← h k,padicValRat.of_int]
    rfl
  unfold query diffVal
  rw [he,he]
  ring

end Erdos52.Geometry
