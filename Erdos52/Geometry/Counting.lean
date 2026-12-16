module

public import Erdos52.Geometry.Points
public import Erdos52.Upstream.Vojta

/-! The count in Theorem A at degree one. The hypothesis on Hit is local
at a single prime. The global bound uses the actual truncated finsum. -/
@[expose] public noncomputable section

namespace Erdos52.Geometry
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

def normIndex (w : Primes F) : ℕ := Ideal.absNorm w.asIdeal

theorem normIndex_injective (h : Module.finrank ℚ F = 1) :
    Function.Injective (normIndex (F := F)) := by
  have aux (w : Primes F) : Ideal.span {(normIndex w : 𝓞 F)} = w.asIdeal := by
    obtain ⟨I,hI⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_singleton_absNorm_le w.asIdeal)
    have hN := congrArg (Ideal.absNorm (S := 𝓞 F)) hI
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, h, pow_one, map_mul] at hN
    have hz : Ideal.absNorm w.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot
    have hone : Ideal.absNorm I = 1 := mul_left_cancel₀ hz (hN.symm.trans (mul_one _).symm)
    rw [Ideal.absNorm_eq_one_iff.mp hone, Ideal.mul_top] at hI
    exact hI
  intro w w' he
  apply IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
  rw [← aux w, ← aux w', he]

theorem discr_zero (E : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField E]
    (hd : Module.finrank ℚ E = 1) : normalizedLogDiscriminant E = 0 := by
  have he := IntermediateField.finrank_eq_one_iff.mp hd
  subst E
  unfold normalizedLogDiscriminant
  rw [NumberField.discr_eq_discr_of_algEquiv _ (IntermediateField.botEquiv ℚ _),
    NumberField.discr_rat]
  simp

theorem count_le_weight {X : Scheme.{0}} {π : X ⟶ sp ℚ}
    (M : CountingModel π) (D : Set X) (x : Pt π F) (h : Module.finrank ℚ F = 1)
    (J : Finset ℕ) (hit : ∀ w, Hit M D x w → normIndex w ∈ J) :
    OAI.NumberTheory.Vojta.count M D x ≤ weight J := by
  have hin := normIndex_injective h
  have hf : {w | Hit M D x w}.Finite :=
    (J.finite_toSet.preimage hin.injOn).subset (fun w hw => hit w hw)
  let S := hf.toFinset
  have hs (w) : w ∈ S ↔ Hit M D x w := hf.mem_toFinset
  unfold OAI.NumberTheory.Vojta.count
  rw [h, Nat.cast_one, div_one, finsum_eq_sum_of_support_subset _ (s := S)]
  · calc
      _ = weight (S.image normIndex) := by
        unfold weight
        rw [Finset.sum_image hin.injOn]
        exact Finset.sum_congr rfl fun w hw => ite_eq_left ((hs w).mp hw)
      _ ≤ weight J := by
        apply weight_mono
        intro p hp
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hp
        exact hit w ((hs w).mp hw)
  · intro w hw
    apply (hs w).mpr
    by_contra hn
    exact hw (ite_eq_right hn)

theorem weight_union_le (I J : Finset ℕ) : weight (I ∪ J) ≤ weight I + weight J := by
  have h : 0 ≤ weight (I ∩ J) := by
    simpa [weight] using weight_mono (Finset.empty_subset (I ∩ J))
  have e : weight (I ∪ J) + weight (I ∩ J) = weight I + weight J :=
    Finset.sum_union_inter
  exact (le_add_of_nonneg_right h).trans e.le

end Erdos52.Geometry
