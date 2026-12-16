module

public import Erdos52.Geometry.Cover
public import Erdos52.Entropy.Law
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Algebra.BigOperators.Associated

/-! The geometric step of entropy recovery. A uniform bound on the atoms
of nonconstant valuation differences forces a second relation of uniformly
positive probability. No independence or equal weights are needed here. -/
@[expose] public noncomputable section
namespace Erdos52.Geometry

open Finset Erdos52.Information
open scoped Classical
variable {b : ℕ} {Ω : Type} [Fintype Ω]

def query (p : ℕ) (i j : Fin (b+1)) (v : Point b) : ℤ :=
  (multiplicity p (v i).natAbs : ℤ) - multiplicity p (v j).natAbs

theorem prime_iff_query {p : ℕ} (hp : p.Prime) {v : Point b} (hv : Valid v) :
    p ∈ primes v ↔ ∃ i j, query p i j v ≠ 0 := by
  have eq (i : Fin (b+1)) :
      multiplicity p (v i).natAbs = 0 ↔ ¬ p ∣ (v i).natAbs := by
    rw [Nat.multiplicity_eq_zero_iff]
    simp [hp.ne_one,hv.2.1 i]
  have nz : coordinateProduct v ≠ 0 :=
    (prod_pos fun j _ => Int.natAbs_pos.mpr (hv.2.1 j)).ne'
  rw [primes, Nat.mem_primeFactors]
  rw [and_iff_right hp, and_iff_left nz]
  unfold coordinateProduct
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨i,_,hi⟩
    obtain ⟨j,hj⟩ := hv.2.2.2 p hp
    exact ⟨i,j,by simp [query,(eq j).mpr hj,eq i,hi]⟩
  · rintro ⟨i,j,h⟩
    by_contra! hn
    exact h (by simp [query,(eq i).mpr (hn i (mem_univ i)),(eq j).mpr (hn j (mem_univ j))])

def Spread (μ : Law Ω) (u : Ω → Point b) (α : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ i j, ∀ z : ℤ,
    (∃ ω, query p i j (u ω) ≠ z) →
      μ.mass (fun ω => query p i j (u ω) = z) ≤ 1 - α

def common (u : Ω → Point b) := support (univ.image u)

theorem prime_frequency {μ : Law Ω} {u : Ω → Point b} (hv : ∀ ω, Valid (u ω))
    {α : ℝ} (hs : Spread μ u α) {p : ℕ} (hp : p ∈ common u) :
    α ≤ μ.mass (fun ω => p ∈ primes (u ω)) := by
  obtain ⟨v,hm,hp⟩ := mem_biUnion.mp hp
  obtain ⟨ω,_,rfl⟩ := mem_image.mp hm
  have pr := (Nat.mem_primeFactors.mp hp).1
  obtain ⟨i,j,h⟩ := (prime_iff_query pr (hv ω)).mp hp
  have he := hs p pr i j 0 ⟨ω,h⟩
  apply le_trans _ (μ.mass_mono (P := fun a => ¬ query p i j (u a) = 0)
    fun a ha => (prime_iff_query pr (hv a)).mpr ⟨i,j,ha⟩)
  linarith only [he,μ.mass_compl (fun a => query p i j (u a) = 0)]

theorem primes_sub (u : Ω → Point b) (ω : Ω) : primes (u ω) ⊆ common u :=
  fun _ hp => mem_biUnion.mpr ⟨u ω,mem_image_of_mem u (mem_univ ω),hp⟩

theorem weight_nonneg (J : Finset ℕ) : 0 ≤ weight J := by
  simpa [weight] using weight_mono (empty_subset J)

theorem expected_weight {μ : Law Ω} {u : Ω → Point b} (hv : ∀ ω, Valid (u ω))
    {α : ℝ} (hs : Spread μ u α) :
    α * weight (common u) ≤ ∑ ω, μ.prob ω * weight (primes (u ω)) := by
  calc
    _ ≤ ∑ p ∈ common u, μ.mass (fun ω => p ∈ primes (u ω)) * Real.log (p : ℝ) := by
      rw [weight,mul_sum]
      apply sum_le_sum
      intro p hp
      have hlog : 0 ≤ Real.log (p : ℝ) := by simpa [weight] using weight_nonneg {p}
      exact mul_le_mul_of_nonneg_right (prime_frequency hv hs hp) hlog
    _ = _ := by
      simp only [Law.mass, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro ω _
      simp only [ite_mul,zero_mul,weight,mul_sum]
      rw [sum_ite_mem, inter_eq_right.mpr (primes_sub u ω)]

def PopularRelation : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ α : ℝ, 0 < α → α ≤ 1 →
    ∃ γ : ℝ, 0 < γ ∧ ∀ {Ω : Type} [Fintype Ω] (μ : Law Ω) (u : Ω → Point b),
      (∀ ω, Valid (u ω)) → Spread μ u α →
      ∃ a : Fin b → ℚ, a ≠ 0 ∧ γ ≤ μ.mass (fun ω => dot a (u ω) = 0)

theorem popular_relation (g : HypothesisG) : PopularRelation := by
  intro b hb α ha ha'
  let L := (2 * ((b : ℝ) + 1)) / α
  have hL : 0 ≤ L := by unfold L; positivity
  obtain ⟨B,hB⟩ := g b hb L hL
  refine ⟨α / 2 / (2 : ℝ)^B,by positivity,?_⟩
  intro Ω _ μ u hv hs
  let R := (univ.image u).filter (fun v => α * weight (common u) / 2 ≤ weight (primes v))
  have hR : R ⊆ univ.image u := filter_subset _ _
  have he : α / 2 ≤ μ.mass (fun ω => u ω ∈ R) := by
    have hf := μ.heavy ha ha' (weight_nonneg (common u)) (fun ω => weight (primes (u ω)))
      (fun _ => weight_nonneg _) (fun ω => weight_mono (primes_sub u ω)) (expected_weight hv hs)
    exact hf.trans (μ.mass_mono fun ω hw => mem_filter.mpr
      ⟨mem_image_of_mem u (mem_univ ω),hw⟩)
  have vr (v) (h : v ∈ R) : Valid v := by
    obtain ⟨ω,_,rfl⟩ := mem_image.mp (hR h)
    exact hv ω
  have bound (S) (sub : S ⊆ R) (hg : General S) : S.card ≤ B := by
    apply hB S (fun v h => vr v (sub h)) hg
    intro v h
    have hw := (mem_filter.mp (sub h)).2
    have hw' := prime_weight_bound (vr v (sub h))
    apply (weight_mono (support_mono (sub.trans hR))).trans
    change weight (common u) ≤ 2 * ((b : ℝ) + 1) / α * (1 + height v)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ ha).mpr
    have hb0 : (0 : ℝ) ≤ b := by positivity
    linarith only [hw,hw',hb0]
  obtain ⟨H,hc,hn,cover⟩ := hyperplane_cover hb R bound
  have hc' : (H.card : ℝ) ≤ (2 : ℝ)^B := by exact_mod_cast hc
  obtain ⟨a,haH,hm⟩ := μ.popular (by positivity) he H
    (fun a ω => dot a (u ω) = 0) (fun ω => cover (u ω)) (by positivity) hc'
  exact ⟨a,hn a haH,hm⟩

end Erdos52.Geometry
