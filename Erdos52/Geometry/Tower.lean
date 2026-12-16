module

public import Erdos52.Geometry.Locus

/-! Abstract the geometry from the original array. The projection to a
prefix admits arbitrarily many continuations in general position, above
every nonempty principal open set of the prefix. -/
@[expose] public noncomputable section
namespace Erdos52.Geometry
open Filter Finset
open scoped Classical
variable {b k : ℕ}

abbrev Ideals (b : ℕ) := ∀ k : ℕ, Ideal (Test b k)

def insertLast {k : ℕ} (v : Fin k → Point b) (z : Point b) : Fin (k+1) → Point b :=
  Fin.lastCases (motive := fun _ => Point b) z v

structure Tower (I : Ideals b) : Prop where
  prime : ∀ k, (I k).IsPrime
  restrict : ∀ {k l : ℕ} (e : Fin l → Fin k), StrictMono e → ∀ p : Test b l,
    MvPolynomial.rename (Prod.map e id) p ∈ I k ↔ p ∈ I l
  abundant : ∀ (k m : ℕ) (p : Test b k), p ∉ I k →
    ∃ v : Fin k → Point b, I k ≤ RingHom.ker (evaluate v) ∧ evaluate v p ≠ 0 ∧
      ∃ S : Finset (Point b), S.card = m ∧ General S ∧
        ∀ z ∈ S, Valid z ∧ I (k+1) ≤ RingHom.ker (evaluate (insertLast v z))

def extendIndex {m : ℕ} (j : Fin m) : Fin (k+1) → Fin (k+m) :=
  Fin.lastCases (motive := fun _ => Fin (k+m)) (j.natAdd k) (Fin.castAdd m)

theorem extendIndex_strict {m : ℕ} (j : Fin m) :
    StrictMono (extendIndex (k := k) j) := by
  intro a c
  refine Fin.lastCases ?_ (fun i => ?_) a
  · exact fun h => False.elim ((Fin.le_last _).not_gt h)
  · refine Fin.lastCases ?_ (fun i' => ?_) c
    · intro _
      simp only [extendIndex,Fin.lastCases_castSucc,Fin.lastCases_last]
      change i.val < k + j.val
      omega
    · intro h
      simp only [extendIndex,Fin.lastCases_castSucc]
      exact show i.val < i'.val from h

theorem ArrayData.tower (A : ArrayData b) : Tower A.locus := by
  refine ⟨A.prime_locus,fun e he p => A.contraction e he p,?_⟩
  intro k m p hp
  let U := (A.samples (k+m)).toFilter
  have he : StrictMono (Fin.castAdd m : Fin k → Fin (k+m)) := fun _ _ h => h
  have hbase : ∀ᶠ w in U,
      A.locus k ≤ RingHom.ker (evaluate (w.2 ∘ Fin.castAdd m)) ∧
      evaluate (w.2 ∘ Fin.castAdd m) p ≠ 0 :=
    (A.samples_project _ he (fun w =>
      A.locus k ≤ RingHom.ker (evaluate w.2) ∧ evaluate w.2 p ≠ 0)).mpr
      ((A.membership k).and (A.avoidance p hp))
  have hext : ∀ᶠ w in U, ∀ j : Fin m, A.locus (k+1) ≤
      RingHom.ker (evaluate (w.2 ∘ extendIndex j)) := by
    apply eventually_all.mpr
    intro j
    exact (A.samples_project _ (extendIndex_strict j) (fun w =>
      A.locus (k+1) ≤ RingHom.ker (evaluate w.2))).mpr (A.membership _)
  obtain ⟨w,⟨hb,hp'⟩,hx,hw⟩ := (hbase.and (hext.and (A.samples_ordered _))).exists
  let v := w.2 ∘ Fin.castAdd m
  let tail (j : Fin m) := w.2 (j.natAdd k)
  have hin : Function.Injective tail := by
    intro i j hij
    have hh := hw.2.1 hij
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hh))
  have hsub : univ.image tail ⊆ A.row w.1 := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact hw.1 _
  refine ⟨v,hb,hp',univ.image tail,?_,(A.general _).subset hsub,?_⟩
  · rw [card_image_of_injective _ hin,card_univ,Fintype.card_fin]
  intro z hz
  refine ⟨A.valid _ _ (hsub hz),?_⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  have e : insertLast v (tail j) = w.2 ∘ extendIndex j := by
    funext i
    refine Fin.lastCases ?_ (fun a => ?_) i <;>
      simp [insertLast,v,tail,extendIndex]
  rw [e]
  exact hx j

end Erdos52.Geometry
