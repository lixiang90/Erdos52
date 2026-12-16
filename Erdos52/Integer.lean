module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! The passage from arbitrarily large positive examples to a uniform lower
bound for nonempty finite subsets of the integers, including both signs. -/
@[expose] public section

namespace Erdos52

open Finset

def sums (A : Finset ℤ) := image₂ (· + ·) A A
def products (A : Finset ℤ) := image₂ (· * ·) A A

noncomputable def growth (A : Finset ℤ) : ℝ :=
  max ((sums A).card : ℝ) ((products A).card : ℝ)

def Positive (A : Finset ℤ) : Prop := ∀ a ∈ A, 0 < a

def LargeExamples (x : ℝ) : Prop :=
  ∀ m : ℕ, ∃ A : Finset ℤ, Positive A ∧ m ≤ A.card ∧ growth A ≤ (A.card : ℝ) ^ (2 - x)

def Bound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, A.Nonempty →
    c * (A.card : ℝ) ^ ((54 : ℝ) / 29 - ε) ≤ growth A

theorem growth_one {A : Finset ℤ} (ha : A.Nonempty) : 1 ≤ growth A := by
  obtain ⟨a,ha⟩ := ha
  have hp : 1 ≤ (sums A).card :=
    card_pos.mpr ⟨a+a, mem_image₂.mpr ⟨a,ha,a,ha,rfl⟩⟩
  exact le_trans (by exact_mod_cast hp) (le_max_left _ _)

theorem growth_mono {A B : Finset ℤ} (h : B ⊆ A) : growth B ≤ growth A := by
  have h' (f : ℤ → ℤ → ℤ) : (image₂ f B B).card ≤ (image₂ f A A).card := by
    apply card_le_card
    intro z hz
    obtain ⟨a,ha,b,hb,he⟩ := mem_image₂.mp hz
    exact mem_image₂.mpr ⟨a,h ha,b,h hb,he⟩
  unfold growth sums products
  exact max_le_max (Nat.cast_le.mpr (h' _)) (Nat.cast_le.mpr (h' _))

def reflect (A : Finset ℤ) : Finset ℤ := A.image (fun x => -x)

theorem reflect_card (A : Finset ℤ) : (reflect A).card = A.card :=
  card_image_of_injective _ neg_injective

theorem growth_reflect (A : Finset ℤ) : growth (reflect A) ≤ growth A := by
  have s : sums (reflect A) ⊆ reflect (sums A) := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_image₂.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨x+y, mem_image₂.mpr ⟨x,hx,y,hy,rfl⟩, by simp [add_comm]⟩
  have p : products (reflect A) ⊆ products A := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_image₂.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact mem_image₂.mpr ⟨x,hx,y,hy,by simp⟩
  have hs := card_le_card s
  rw [reflect_card] at hs
  exact max_le_max (Nat.cast_le.mpr hs) (Nat.cast_le.mpr (card_le_card p))

theorem choose_sign (A : Finset ℤ) (h : 1 < A.card) :
    ∃ B : Finset ℤ, Positive B ∧ A.card ≤ 3 * B.card ∧ growth B ≤ growth A := by
  let P := A.filter (fun a => 0 < a)
  let M := A.filter (fun a => a < 0)
  have cover : A ⊆ insert 0 (P ∪ M) := by
    intro a ha
    rcases lt_trichotomy a 0 with hm|rfl|hp
    · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨ha,hm⟩))
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨ha,hp⟩))
  have hc := (card_le_card cover).trans (card_insert_le _ _)
  have hu := card_union_le P M
  rcases le_total M.card P.card with h'|h'
  · exact ⟨P, fun _ ha => (mem_filter.mp ha).2, by omega,
      growth_mono (filter_subset _ _)⟩
  · refine ⟨reflect M, ?_, by rw [reflect_card]; omega,
      (growth_reflect M).trans (growth_mono (filter_subset _ _))⟩
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact neg_pos.mpr (mem_filter.mp hx).2

/-- The only asymptotic input needed for the integer argument. -/
theorem from_no_examples
    (h : ∀ x : ℝ, 4 / 29 < x → x < 1 → ¬ LargeExamples x) : Bound := by
  intro ε he
  let x : ℝ := min (1 / 2) (4 / 29 + ε)
  have hx : 4 / 29 < x := lt_min (by norm_num) (by linarith)
  have hhalf : x ≤ 1 / 2 := min_le_left _ _
  have hx' : x < 1 := by linarith
  have hxε : x ≤ 4 / 29 + ε := min_le_right _ _
  let p := 2 - x
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hε : 54 / 29 - ε ≤ p := by dsimp [p]; linarith
  obtain ⟨m,hm⟩ := not_forall.mp (h x hx hx')
  let d : ℝ := 3 * (m + 1 : ℝ)
  have hd : 3 ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpos : 0 < d := by linarith
  refine ⟨1 / d ^ p, by positivity, ?_⟩
  intro A ha
  have ha' : (1 : ℝ) ≤ A.card := by exact_mod_cast (show 1 ≤ A.card from card_pos.mpr ha)
  have h1 := growth_one ha
  have H : (A.card : ℝ) ^ p ≤ d ^ p * growth A := by
    by_cases hsmall : (A.card : ℝ) ≤ d
    · exact (Real.rpow_le_rpow (by positivity) hsmall hp).trans
        (le_mul_of_one_le_right (Real.rpow_nonneg hpos.le p) h1)
    have big : d < A.card := lt_of_not_ge hsmall
    have hbig : (1 : ℝ) < A.card := by linarith
    obtain ⟨B,hB,hc,hg⟩ := choose_sign A (by exact_mod_cast hbig)
    have hc' : (A.card : ℝ) ≤ 3 * (B.card : ℝ) := by exact_mod_cast hc
    have hmb : (m : ℝ) ≤ B.card := by dsimp [d] at big; linarith
    have hl : (B.card : ℝ) ^ p ≤ growth B :=
      le_of_not_ge (fun hle => hm ⟨B,hB,by exact_mod_cast hmb,hle⟩)
    have hcard : (A.card : ℝ) ≤ d * B.card :=
      hc'.trans (mul_le_mul_of_nonneg_right hd (by positivity))
    calc
      _ ≤ (d * B.card : ℝ) ^ p := Real.rpow_le_rpow (by positivity) hcard hp
      _ = d ^ p * (B.card : ℝ) ^ p := Real.mul_rpow hpos.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hl.trans hg) (by positivity)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity : 0 < d ^ p), mul_comm]
  exact (Real.rpow_le_rpow_of_exponent_le ha' hε).trans H

end Erdos52
