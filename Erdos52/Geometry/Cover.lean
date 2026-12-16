module

public import Erdos52.Geometry.Points
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! General position and finite covers by rational hyperplanes. -/
@[expose] public noncomputable section
namespace Erdos52.Geometry
open Finset
variable {b : ℕ}

def evaluations (T : Finset (Point b)) : (Fin b → ℚ) →ₗ[ℚ] (T → ℚ) where
  toFun a v := dot a v.val
  map_add' := by
    intro a c
    funext v
    simp [dot,add_mul,sum_add_distrib]
  map_smul' := by
    intro q a
    funext v
    simp [dot,mul_assoc,mul_sum]

theorem annihilator (T : Finset (Point b)) (h : T.card < b) :
    ∃ a : Fin b → ℚ, a ≠ 0 ∧ ∀ v ∈ T, dot a v = 0 := by
  have hin : ¬ Function.Injective (evaluations T) := by
    intro hi
    have := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at this
    omega
  unfold Function.Injective at hin
  push Not at hin
  obtain ⟨a,c,hac,hne⟩ := hin
  refine ⟨a-c,sub_ne_zero.mpr hne,?_⟩
  intro v hv
  have hz : evaluations T (a-c) = 0 := by rw [map_sub,hac,sub_self]
  exact congrFun hz ⟨v,hv⟩

theorem forced_span {S : Finset (Point b)} (hg : General S)
    (p : Point b) (hn : ¬ General (insert p S)) :
    ∃ T ⊆ S, T.card < b ∧
      ∀ a : Fin b → ℚ, (∀ v ∈ T, dot a v = 0) → dot a p = 0 := by
  unfold General at hn
  push Not at hn
  obtain ⟨U,hU,hb,c,hc,v,hv,hne⟩ := hn
  have hp : p ∈ U := by
    by_contra h
    exact hne (hg U ((subset_insert_iff_of_notMem h).mp hU) hb c hc v hv)
  have sub : U.erase p ⊆ S := by
    intro w hw
    obtain ⟨ht,hm⟩ := mem_erase.mp hw
    exact (mem_insert.mp (hU hm)).resolve_left ht
  have hcp : c p ≠ 0 := by
    intro he
    have hvp : v ≠ p := fun e => hne (e ▸ he)
    refine hne (hg (U.erase p) sub ((card_le_card (erase_subset p U)).trans hb)
      c ?_ v (mem_erase.mpr ⟨hvp,hv⟩))
    intro i
    have H := sum_erase_add U (fun w => c w * (w i.castSucc : ℚ)) hp
    rw [hc i,he,zero_mul,add_zero] at H
    exact H
  refine ⟨U.erase p, sub, by rw [card_erase_of_mem hp]; have := card_pos.mpr ⟨p,hp⟩; omega, ?_⟩
  intro a ha
  have he : ∑ w ∈ U, c w * dot a w = 0 := by
    unfold dot
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    calc
      _ = a i * ∑ w ∈ U, c w * (w i.castSucc : ℚ) := by
        rw [mul_sum]
        exact sum_congr rfl (fun w _ => mul_left_comm _ _ _)
      _ = 0 := by rw [hc i,mul_zero]
  rw [← sum_erase_add U _ hp, sum_eq_zero (fun w hw => by rw [ha w hw,mul_zero]),
    zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left hcp

theorem hyperplane_cover (hb : 2 ≤ b) (R : Finset (Point b)) {B : ℕ}
    (bound : ∀ S ⊆ R, General S → S.card ≤ B) :
    ∃ H : Finset (Fin b → ℚ), H.card ≤ 2^B ∧ (∀ a ∈ H, a ≠ 0) ∧
      ∀ p ∈ R, ∃ a ∈ H, dot a p = 0 := by
  classical
  let candidates := R.powerset.filter General
  have h0 : General (∅ : Finset (Point b)) := by
    intro S hS _ _ _ v hv
    exact False.elim (notMem_empty v (hS hv))
  have hmem (T) : T ∈ candidates ↔ T ⊆ R ∧ General T := by
    simp only [candidates, mem_filter, mem_powerset]
  obtain ⟨S,hS,hmax⟩ := exists_max_image candidates card
    ⟨∅,(hmem _).mpr ⟨empty_subset _,h0⟩⟩
  obtain ⟨sub,hg⟩ := (hmem _).mp hS
  let small := S.powerset.filter (fun T => T.card < b)
  have aux (T : Finset (Point b)) : ∃ a : Fin b → ℚ,
      T ∈ small → a ≠ 0 ∧ ∀ v ∈ T, dot a v = 0 := by
    by_cases ht : T ∈ small
    · obtain ⟨a,ha⟩ := annihilator T (mem_filter.mp ht).2
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun h => (ht h).elim⟩
  choose a ha using aux
  refine ⟨small.image a, ?_, ?_, ?_⟩
  · apply card_image_le.trans
    apply (card_le_card (filter_subset _ _)).trans
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (bound S sub hg)
  · intro z hz
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hz
    exact (ha T ht).1
  intro p hp
  by_cases h : p ∈ S
  · have hm : {p} ∈ small := mem_filter.mpr
      ⟨mem_powerset.mpr (singleton_subset_iff.mpr h),by rw [card_singleton]; omega⟩
    exact ⟨a {p},mem_image_of_mem a hm,(ha _ hm).2 p (mem_singleton_self _)⟩
  have hn : ¬ General (insert p S) := by
    intro he
    have H := hmax _ ((hmem _).mpr ⟨insert_subset hp sub,he⟩)
    rw [card_insert_of_notMem h] at H
    omega
  obtain ⟨T,ht,hl,hd⟩ := forced_span hg p hn
  have hm : T ∈ small := mem_filter.mpr ⟨mem_powerset.mpr ht,hl⟩
  exact ⟨a T,mem_image_of_mem a hm,hd _ (ha T hm).2⟩

end Erdos52.Geometry
