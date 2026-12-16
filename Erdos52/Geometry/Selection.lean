module

public import Erdos52.Geometry.Positions

/-! Select the ordered tuples inside actual rows, keeping the row number
as a coordinate of the ultrafilter. -/
@[expose] public noncomputable section
namespace Erdos52.Geometry
open Filter Finset
open scoped Classical
variable {b k l : ℕ}

def Ordered (R : Finset (Point b)) (v : Fin k → Point b) : Prop :=
  (∀ i, v i ∈ R) ∧ Function.Injective v ∧ ∀ i j, i < j → height (v i) ≤ height (v j)

theorem ordered_list (R : Finset (Point b)) (k : ℕ) (hk : k ≤ R.card) :
    ∃ v : Fin k → Point b, Ordered R v := by
  induction k generalizing R with
  | zero =>
    exact ⟨fun i => i.elim0,fun i => i.elim0,fun {i} => i.elim0,fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨x,hx,hmin⟩ := exists_min_image R height (card_pos.mp (by omega))
    obtain ⟨w,hw,hi,ho⟩ := ih (R.erase x) (by rw [card_erase_of_mem hx]; omega)
    have hr (i) : w i ∈ R := (mem_erase.mp (hw i)).2
    refine ⟨Fin.cons x w,?_,Fin.cons_injective_iff.mpr ⟨?_,hi⟩,?_⟩
    · intro i
      exact Fin.cases (by simpa) (fun j => by simpa using hr j) i
    · rintro ⟨i,he⟩
      exact (mem_erase.mp (hw i)).1 he
    · intro i
      refine Fin.cases ?_ (fun a => ?_) i
      · intro j
        refine Fin.cases ?_ (fun c _ => ?_) j
        · simp
        · simpa using hmin _ (hr c)
      · intro j
        refine Fin.cases ?_ (fun c h => ?_) j
        · simp
        · simpa using ho a c (Fin.succ_lt_succ_iff.mp h)

namespace ArrayData
variable (A : ArrayData b)

def list (n : ℕ) : Fin n → Point b := (ordered_list (A.row n) n (A.large n).le).choose

theorem ordered (n : ℕ) : Ordered (A.row n) (A.list n) :=
  (ordered_list (A.row n) n (A.large n).le).choose_spec

def readAt (n i : ℕ) : Point b := if h : i < n then A.list n ⟨i,h⟩ else 0

abbrev Sample (b k : ℕ) := ℕ × (Fin k → Point b)

def samples (k : ℕ) : Ultrafilter (Sample b k) :=
  (positions k).bind fun z => largeNat.map fun n => (n,A.readAt n ∘ z)

theorem samples_iff (p : Sample b k → Prop) :
    (∀ᶠ w in (A.samples k).toFilter, p w) ↔
      ∀ᶠ z in (positions k).toFilter, ∀ᶠ n in largeNat.toFilter, p (n,A.readAt n ∘ z) := Iff.rfl

theorem samples_project (e : Fin l → Fin k) (he : StrictMono e) (p : Sample b l → Prop) :
    (∀ᶠ w in (A.samples k).toFilter, p (w.1,w.2 ∘ e)) ↔
      ∀ᶠ w in (A.samples l).toFilter, p w := by
  rw [samples_iff,samples_iff]
  exact restrict_positions e he (fun y => ∀ᶠ n in largeNat.toFilter, p (n,A.readAt n ∘ y))

theorem samples_large (k r : ℕ) : ∀ᶠ w in (A.samples k).toFilter, r ≤ w.1 := by
  rw [samples_iff]
  exact Eventually.of_forall fun _ => (large_gt r).mono fun _ h => h.le

theorem samples_ordered (k : ℕ) :
    ∀ᶠ w in (A.samples k).toFilter, Ordered (A.row w.1) w.2 := by
  rw [samples_iff]
  filter_upwards [positions_inc k 0] with z hz
  have ht : ∀ᶠ n in largeNat.toFilter, ∀ i, z i < n := eventually_all.mpr fun i => large_gt _
  filter_upwards [ht] with n hn
  let f := fun i => (⟨z i,hn i⟩ : Fin n)
  have hf : StrictMono f := fun _ _ hij => hz.2 hij
  have e : A.readAt n ∘ z = A.list n ∘ f := by
    funext i
    simp [readAt,hn i,f]
  change Ordered (A.row n) (A.readAt n ∘ z)
  rw [e]
  exact ⟨fun _ => (A.ordered n).1 _,(A.ordered n).2.1.comp hf.injective,
    fun _ _ hij => (A.ordered n).2.2 _ _ (hf hij)⟩

def block {t m : ℕ} (w : Sample b (t+m)) (h : Ordered (A.row w.1) w.2) :
    Block A t m w.1 where
  pre i := w.2 (i.castAdd m)
  tail j := w.2 (j.natAdd t)
  pre_mem i := h.1 _
  tail_mem j := h.1 _
  ordered i j := h.2.2 _ _ (by change i.val < t + j.val; omega)

end ArrayData
end Erdos52.Geometry
