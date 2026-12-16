module

public import Erdos52.Geometry.Transcendence
public import Mathlib.Algebra.MvPolynomial.Equiv

/-! A fixed choice of independent coordinates in the tail.
Working over the prefix coordinate rings avoids choices of embeddings
between fraction fields. Independence means that a polynomial relation
in the marked coordinates vanishes coefficient by coefficient. -/
@[expose] public noncomputable section
namespace Erdos52.Geometry
open Finset MvPolynomial
open scoped Classical
variable {b k l : ℕ} {I : Ideals b} {s : Finset (Fin b)}

def mark (k : ℕ) (s : Finset (Fin b)) : MvPolynomial s (Test b k) →+* Test b (k+1) :=
  eval₂Hom (prefixHom b k) (fun j : s => X (Fin.last k,j.val))

def FreeAt (I : Ideals b) (k : ℕ) (s : Finset (Fin b)) : Prop :=
  ∀ P : MvPolynomial s (Test b k), mark k s P ∈ I (k+1) → ∀ d, P.coeff d ∈ I k

theorem Tower.singleton_free (h : Tower I) (hb : 2 ≤ b) (k : ℕ) :
    FreeAt I k {⟨0,by omega⟩} := by
  let i : Fin b := ⟨0,by omega⟩
  let t : Finset (Fin b) := {i}
  let _ : Unique t := {
    default := ⟨i,mem_singleton_self _⟩
    uniq := fun x => Subtype.ext (mem_singleton.mp x.property) }
  change FreeAt I k t
  intro P hP d
  let e := MvPolynomial.uniqueAlgEquiv (Test b k) t
  have hp : (e P).eval₂ (prefixHom b k) (X (Fin.last k,i)) ∈ I (k+1) := by
    change Polynomial.eval₂ _ (X (Fin.last k,(default : t).val))
      (MvPolynomial.uniqueAlgEquiv (Test b k) t P) ∈ I (k+1)
    rw [MvPolynomial.eval₂_uniqueAlgEquiv (a := fun j : t => X (Fin.last k,j.val))]
    exact hP
  have he : P.coeff d = (e P).coeff (d default) := by
    simpa only [e,AlgEquiv.symm_apply_apply] using MvPolynomial.coeff_uniqueAlgEquiv_symm (Test b k) (e P) d
  rw [he]
  exact h.transcendental hb (e P) hp _

def shift (b k : ℕ) : Test b k →+* Test b (k+1) :=
  (rename (Prod.map Fin.succ id)).toRingHom

/-- Inserting a block before both the prefix and the new point commutes
with adjoining the marked coordinates of that point. -/
theorem shift_mark (s : Finset (Fin b)) (k : ℕ) :
    (shift b (k+1)).comp (mark k s) =
      (mark (k+1) s).comp (MvPolynomial.map (shift b k)) := by
  apply MvPolynomial.ringHom_ext
  · intro p
    simp only [RingHom.comp_apply,mark,eval₂Hom_C,map_C,shift,prefixHom,
      AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,rename_rename]
    rfl
  · intro j
    simp [mark,shift,eval₂Hom_X']

theorem Tower.free_pred (h : Tower I) (hs : FreeAt I (k+1) s) : FreeAt I k s := by
  intro p hp d
  have hh := (h.restrict _ Fin.strictMono_succ _).mpr hp
  change shift b (k+1) (mark k s p) ∈ I (k+2) at hh
  rw [← RingHom.comp_apply,shift_mark,RingHom.comp_apply] at hh
  have hc := hs _ hh d
  rw [MvPolynomial.coeff_map] at hc
  exact (h.restrict _ Fin.strictMono_succ _).mp hc

theorem Tower.free_earlier (h : Tower I) (hkl : k ≤ l) (hs : FreeAt I l s) :
    FreeAt I k s := by
  induction hkl with
  | refl => exact hs
  | step _ ih => exact ih (h.free_pred hs)

def choices (I : Ideals b) (k : ℕ) : Finset (Finset (Fin b)) :=
  univ.filter (FreeAt I k)

theorem Tower.stabilizes (h : Tower I) :
    ∃ t, ∀ l, t ≤ l → choices I l = choices I t := by
  have he : ∃ n, ∃ k, (choices I k).card = n := ⟨_,0,rfl⟩
  obtain ⟨t,ht⟩ := Nat.find_spec he
  refine ⟨t,fun l hl => eq_of_subset_of_card_le ?_ ?_⟩
  · intro s hs
    exact mem_filter.mpr ⟨mem_univ _,h.free_earlier hl (mem_filter.mp hs).2⟩
  · rw [ht]
    exact Nat.find_min' he ⟨l,rfl⟩

/-- A single nonempty set of coordinates of maximal relative rank
works for all subsequent blocks, even relative to the whole past. -/
structure Stable (I : Ideals b) (t : ℕ) (s : Finset (Fin b)) : Prop where
  positive : 0 < s.card
  free : ∀ l, t ≤ l → FreeAt I l s
  maximal : ∀ l, t ≤ l → ∀ u, FreeAt I l u → u.card ≤ s.card

theorem Tower.stable (h : Tower I) (hb : 2 ≤ b) : ∃ t s, Stable I t s := by
  obtain ⟨t,ht⟩ := h.stabilizes
  have hm : ∀ k u, u ∈ choices I k ↔ FreeAt I k u := by simp [choices]
  have hi := (hm _ _).mpr (h.singleton_free hb t)
  obtain ⟨s,hs,hmax⟩ := exists_max_image (choices I t) card ⟨_,hi⟩
  refine ⟨t,s,?_,?_,?_⟩
  · exact (show 0 < _ by rw [card_singleton]; decide).trans_le (hmax _ hi)
  · intro l hl
    rwa [← hm,ht l hl]
  · intro l hl u hu
    exact hmax u (by rwa [← ht l hl,hm])

end Erdos52.Geometry
