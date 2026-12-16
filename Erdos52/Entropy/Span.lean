module

public import Erdos52.Geometry.Primitive

/-! A finite descent for nondegenerate sums. Among the nonconstant
coordinates choose a smallest set spanning the constant function 1.
A second relation allows one to erase a coordinate. This replaces the
recursive compression of subblocks by an integer potential. -/
@[expose] public noncomputable section

namespace Erdos52.Recovery
open Finset
open scoped Classical
variable {Ω Λ ι : Type} [Fintype ι]

def Admissible (F : Ω → ι → ℚ) : Prop :=
  (∀ i, ∑ j, F i j = 1) ∧
    ∀ i, ∀ S : Finset ι, S.Nonempty → ∑ j ∈ S, F i j ≠ 0

theorem Admissible.ne {F : Ω → ι → ℚ} (h : Admissible F) (i j) : F i j ≠ 0 := by
  simpa using h.2 i {j} (singleton_nonempty _)

def Spans (F : Ω → ι → ℚ) (S : Finset ι) : Prop :=
  ∃ c : ι → ℚ, ∀ i, ∑ j ∈ S, c j * F i j = 1

def missing (F : Ω → ι → ℚ) := univ.powerset.filter (fun S => ¬ Spans F S)

theorem missing_subset (F : Ω → ι → ℚ) (f : Λ → Ω) :
    missing (F ∘ f) ⊆ missing F := by
  intro S hs
  obtain ⟨h,hn⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨h,?_⟩
  rintro ⟨c,hc⟩
  exact hn ⟨c,fun i => hc (f i)⟩

theorem missing_le (F : Ω → ι → ℚ) : (missing F).card ≤ 2 ^ Fintype.card ι := by
  simpa [missing] using card_le_card (filter_subset (fun S => ¬ Spans F S) univ.powerset)

theorem spans_of_changes {F : Ω → ι → ℚ} (h : Admissible F)
    {i k : Ω} (hneq : F i ≠ F k) :
    ∃ S : Finset ι, Spans F S ∧ ∀ j ∈ S, ∃ w, F w j ≠ F i j := by
  let S := univ.filter (fun j => ∃ w, F w j ≠ F i j)
  have hn : S.Nonempty := by
    by_contra he
    apply hneq
    funext j
    by_contra hj
    exact he ⟨j,mem_filter.mpr ⟨mem_univ _,k,Ne.symm hj⟩⟩
  have he (w) : ∑ j ∈ S, F w j = ∑ j ∈ S, F i j := by
    have ho : ∑ j ∈ univ \ S, F w j = ∑ j ∈ univ \ S, F i j := by
      apply sum_congr rfl
      intro j hj
      by_contra hj'
      exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,w,hj'⟩)
    have hl := sum_sdiff (f := F w) (subset_univ S)
    have hr := sum_sdiff (f := F i) (subset_univ S)
    rw [ho,h.1] at hl
    rw [h.1] at hr
    exact add_left_cancel (hl.trans hr.symm)
  refine ⟨S,⟨fun _ => (∑ j ∈ S, F i j)⁻¹,?_⟩,fun _ hj => (mem_filter.mp hj).2⟩
  intro w
  rw [← mul_sum,he w,inv_mul_cancel₀ (h.2 i S hn)]

structure BasisBlock (F : Ω → ι → ℚ) where
  S : Finset ι
  size : 2 ≤ S.card
  c : ι → ℚ
  nonzero : ∀ j ∈ S, c j ≠ 0
  repr : ∀ i, ∑ j ∈ S, c j * F i j = 1
  minimal : ∀ j ∈ S, ¬ Spans F (S.erase j)

theorem choose_block {F : Ω → ι → ℚ} (h : Admissible F)
    {i k : Ω} (hneq : F i ≠ F k) : Nonempty (BasisBlock F) := by
  obtain ⟨R,hr,hc⟩ := spans_of_changes h hneq
  let D := R.powerset.filter (Spans F)
  obtain ⟨S,hs,hmin⟩ := exists_min_image D card
    ⟨R,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hr⟩⟩
  obtain ⟨hsr,c,he⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hsr
  have hno (j) (hj : j ∈ S) : ¬ Spans F (S.erase j) := by
    intro ht
    exact (card_erase_lt_of_mem hj).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset j S).trans sub),ht⟩))
  have hn (j) (hj : j ∈ S) : c j ≠ 0 := by
    intro hz
    apply hno j hj
    refine ⟨c,fun w => ?_⟩
    have hh := sum_erase_add S (fun l => c l * F w l) hj
    rwa [he,hz,zero_mul,add_zero] at hh
  refine ⟨⟨S,?_,c,hn,he,hno⟩⟩
  by_contra! hh
  have hp : 0 < S.card := by
    by_contra! hz
    have h0 := card_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
    have := he i
    simp [h0] at this
  obtain ⟨j,hj⟩ := card_eq_one.mp (show S.card = 1 by omega)
  have hjs : j ∈ S := hj.symm ▸ mem_singleton_self _
  obtain ⟨w,hw⟩ := hc j (sub hjs)
  have hmul := (he w).trans (he i).symm
  rw [hj,sum_singleton,sum_singleton] at hmul
  exact hw (mul_left_cancel₀ (hn j hjs) hmul)

theorem BasisBlock.drop {F : Ω → ι → ℚ} (B : BasisBlock F) (f : Λ → Ω)
    (d : ι → ℚ) (nz : ∃ j ∈ B.S, d j ≠ 0)
    (hd : ∀ w, ∑ j ∈ B.S, d j * (B.c j * F (f w) j) = 0) :
    (missing (F ∘ f)).card < (missing F).card := by
  obtain ⟨j,hj,hne⟩ := nz
  have he : Spans (F ∘ f) (B.S.erase j) := by
    let a := fun l => B.c l - (d j)⁻¹ * (d l * B.c l)
    have ha : a j = 0 := by simp [a,← mul_assoc,hne]
    refine ⟨a,fun w => ?_⟩
    have hall : ∑ l ∈ B.S, a l * F (f w) l = 1 := by
      calc
        _ = ∑ l ∈ B.S, B.c l * F (f w) l -
            (d j)⁻¹ * ∑ l ∈ B.S, d l * (B.c l * F (f w) l) := by
          rw [mul_sum,← sum_sub_distrib]
          exact sum_congr rfl (fun l _ => by unfold a; ring)
        _ = _ := by rw [B.repr,hd,mul_zero,sub_zero]
    have ht := sum_erase_add B.S (fun l => a l * F (f w) l) hj
    rw [ha,zero_mul,add_zero,hall] at ht
    exact ht
  apply card_lt_card
  refine ⟨missing_subset F f,?_⟩
  intro hs
  exact (mem_filter.mp (hs (show B.S.erase j ∈ missing F from
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),B.minimal j hj⟩))).2 he

end Erdos52.Recovery
