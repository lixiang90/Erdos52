module

public import Erdos52.Geometry.Amplify
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Fin.Tuple

/-! An alternative to the diagonal Ramsey extraction. Integrate over
positions first in the quantifier order, and over the row last. Every
fixed finite increasing list of positions eventually fits in the row.
The resulting ultrafilters are consistent under every increasing injection. -/
@[expose] public noncomputable section
namespace Erdos52.Geometry
open Filter Finset
open scoped Classical

def largeNat : Ultrafilter ℕ := Ultrafilter.of atTop

theorem large_gt (a : ℕ) : ∀ᶠ n in largeNat.toFilter, a < n :=
  (eventually_gt_atTop a).filter_mono (Ultrafilter.of_le _)

def positions : (k : ℕ) → Ultrafilter (Fin k → ℕ)
  | 0 => pure (fun i => i.elim0)
  | k + 1 => largeNat.bind fun a =>
      (positions k).map (Fin.cons (α := fun _ => ℕ) a)

theorem pos_succ {k : ℕ} (p : (Fin (k+1) → ℕ) → Prop) :
    (∀ᶠ z in (positions (k+1)).toFilter, p z) ↔
      ∀ᶠ a in largeNat.toFilter, ∀ᶠ z in (positions k).toFilter, p (Fin.cons a z) := by
  rw [positions]
  rfl

theorem positions_inc (k a : ℕ) :
    ∀ᶠ z in (positions k).toFilter, (∀ i, a < z i) ∧ StrictMono z := by
  induction k generalizing a with
  | zero => exact Eventually.of_forall fun _ => ⟨fun i => i.elim0,fun {i} => i.elim0⟩
  | succ k ih =>
    rw [pos_succ]
    filter_upwards [large_gt a] with n hn
    filter_upwards [ih n] with z hz
    refine ⟨?_,Fin.strictMono_cons.mpr hz⟩
    intro i
    exact Fin.cases (by simpa) (fun j => by simpa using hn.trans (hz.1 j)) i

theorem restrict_positions {k l : ℕ} (e : Fin l → Fin k) (he : StrictMono e)
    (p : (Fin l → ℕ) → Prop) :
    (∀ᶠ z in (positions k).toFilter, p (z ∘ e)) ↔ ∀ᶠ y in (positions l).toFilter, p y := by
  induction k generalizing l with
  | zero =>
    cases l with
    | zero =>
      have eq (z : Fin 0 → ℕ) : z ∘ e = z := Subsingleton.elim _ _
      simp only [eq]
    | succ l => exact (e 0).elim0
  | succ k ih =>
    cases l with
    | zero =>
      have h (j) (f : Fin 0 → Fin j) :
          (∀ᶠ z in (positions j).toFilter, p (z ∘ f)) ↔ p (fun i => i.elim0) := by
        have hh (z : Fin j → ℕ) : z ∘ f = fun i => i.elim0 := Subsingleton.elim _ _
        simp only [hh,eventually_const]
      rw [h]
      rfl
    | succ l =>
      rw [pos_succ]
      by_cases h : e 0 = 0
      · let f (i : Fin l) := (e i.succ).pred (by rw [← h]; exact (he (Fin.succ_pos _)).ne')
        have hf : StrictMono f := fun _ _ hij => Fin.pred_lt_pred_iff.mpr
          (he (Fin.succ_lt_succ_iff.mpr hij))
        have hh (a : ℕ) (z : Fin k → ℕ) : Fin.cons a z ∘ e =
            Fin.cons (α := fun _ => ℕ) a (z ∘ f) := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [h]
          · rw [Function.comp_apply,Fin.cons_succ,Function.comp_apply]
            conv_lhs => arg 3; rw [← Fin.succ_pred (e j.succ) (by rw [← h]; exact (he (Fin.succ_pos _)).ne')]
            rw [Fin.cons_succ]
        rw [pos_succ]
        have haux (a) := ih f hf (fun w => p (Fin.cons a w))
        simp_rw [hh,haux]
      · have hn (i) : e i ≠ 0 := (lt_of_lt_of_le (Fin.pos_of_ne_zero h)
          (he.monotone (Fin.zero_le i))).ne'
        let f (i) := (e i).pred (hn i)
        have hf : StrictMono f := fun _ _ hij => Fin.pred_lt_pred_iff.mpr (he hij)
        have hh (a : ℕ) (z : Fin k → ℕ) : Fin.cons a z ∘ e = z ∘ f := by
          funext i
          change Fin.cons (α := fun _ => ℕ) a z (e i) = z (f i)
          conv_lhs => arg 3; rw [← Fin.succ_pred (e i) (hn i)]
          rw [Fin.cons_succ]
        simp_rw [hh]
        rw [eventually_const]
        exact ih f hf p

end Erdos52.Geometry
