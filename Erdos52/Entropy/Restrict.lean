module

public import Erdos52.Entropy.Descent

/-! Remove null outcomes after restriction. This is needed to apply
the positive-law induction on a strictly smaller finite sample space. -/
@[expose] public noncomputable section
namespace Erdos52.Information.Law

open Finset
open scoped Classical
variable {Ω Λ α β : Type} [Fintype Ω] [Fintype Λ] (μ : Law Ω) (ν : Law Λ)

abbrev Active := {i : Ω // 0 < μ.prob i}

theorem sum_active (f : Ω → ℝ) (h : ∀ i, μ.prob i = 0 → f i = 0) :
    (∑ i : μ.Active, f i.val) = ∑ i, f i := by
  have he := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < μ.prob i) f
  have hz : ∑ i : {i : Ω // ¬ 0 < μ.prob i}, f i.val = 0 :=
    sum_eq_zero fun i _ => h i.val (le_antisymm (le_of_not_gt i.property) (μ.nonneg _))
  rw [hz,add_zero] at he
  exact he

def trim : Law μ.Active where
  prob i := μ.prob i.val
  nonneg i := i.property.le
  total := (μ.sum_active μ.prob (fun _ h => h)).trans μ.total

theorem trim_pos (i) : 0 < μ.trim.prob i := i.property

theorem active_le : Fintype.card μ.Active ≤ Fintype.card Ω :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

theorem active_lt {i : Ω} (h : μ.prob i = 0) :
    Fintype.card μ.Active < Fintype.card Ω := by
  apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
  intro he
  obtain ⟨j,hj⟩ := he i
  exact j.property.ne' ((congrArg μ.prob hj).trans h)

def Preserves (f : Ω → Λ) : Prop := ∀ g : Λ → ℝ,
  ∑ i, μ.prob i * g (f i) = ∑ j, ν.prob j * g j

theorem preserves_trim : μ.trim.Preserves μ Subtype.val :=
  fun g => μ.sum_active (fun i => μ.prob i * g i) (fun _ h => by simp [h])

theorem preserves_prod :
    (μ.trim.independent ν.trim).Preserves (μ.independent ν)
      (fun w => (w.1.val,w.2.val)) := by
  intro g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  let f := fun i j => μ.prob i * ν.prob j * g (i,j)
  calc
    _ = ∑ i : μ.Active, ∑ j, f i.val j := by
      apply sum_congr rfl
      intro i _
      exact ν.sum_active (f i.val) (fun j h => by simp [f,h])
    _ = _ := μ.sum_active (fun i => ∑ j, f i j) (fun i h => by simp [f,h])

theorem entropy_map {f : Ω → Λ} (h : μ.Preserves ν f) (X : Λ → α) :
    μ.entropy (X ∘ f) = ν.entropy X := by
  have he (x) : μ.atom (X ∘ f) x = ν.atom X x := by
    simpa [atom,mass] using h (fun j => if X j = x then 1 else 0)
  change (∑ i, μ.prob i * -Real.log (μ.atom (X ∘ f) (X (f i)))) = _
  simp_rw [he]
  exact h (fun j => -Real.log (ν.atom X (X j)))

theorem trim_objective (θ : ℝ) (F : Ω → α → ℚ) (G : Λ → α → ℚ) :
    μ.trim.objective ν.trim θ (F ∘ Subtype.val) (G ∘ Subtype.val)
      (Erdos52.Recovery.product (F ∘ Subtype.val) (G ∘ Subtype.val)) =
    μ.objective ν θ F G (Erdos52.Recovery.product F G) := by
  unfold objective
  rw [entropy_map _ _ μ.preserves_trim,entropy_map _ _ ν.preserves_trim]
  exact congrArg (_ - ·) (entropy_map _ _ (μ.preserves_prod ν) (Erdos52.Recovery.product F G))

theorem given_constant {X : Ω → α} {i : Ω} (h : 0 < μ.prob i)
    (hc : ∀ j, X j = X i) : μ.given X i = μ := by
  have he {p q : Law Ω} (e : p.prob = q.prob) : p = q := by cases p; cases q; congr
  apply he
  funext j
  rw [given_prob _ h,ite_eq_left (hc j),show μ.atom X (X i) = 1 from μ.mass_all hc,div_one]

theorem given_active {X : Ω → α} {i : Ω} (h : 0 < μ.prob i)
    (j : (μ.given X i).Active) : X j.val = X i := by
  by_contra hn
  have := j.property
  rw [μ.given_prob h,ite_eq_right hn,zero_div] at this
  exact this.false

theorem given_small {X : Ω → α} {i : Ω} (h : 0 < μ.prob i) (h' : μ.given X i ≠ μ) :
    Fintype.card (μ.given X i).Active < Fintype.card Ω := by
  by_contra hn
  have hc (j) : X j = X i := by
    by_contra he
    exact hn ((μ.given X i).active_lt (i := j) (by rw [μ.given_prob h,ite_eq_right he,zero_div]))
  exact h' (μ.given_constant h hc)

end Erdos52.Information.Law
