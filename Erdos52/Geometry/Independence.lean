module

public import Erdos52.Geometry.Generic

/-! An additional linear relation over the relative algebraic closure
would force too many tail points into a proper rational hyperplane. -/
@[expose] public noncomputable section
namespace Erdos52.Geometry.ArrayData
open Filter Finset
open scoped Classical
attribute [local instance] prime_locus
variable {b k m : ℕ} (A : ArrayData b)

theorem hyperplane_samples (k m : ℕ) (S : Finset (Fin m))
    (a : Fin b → A.Ultra (k+m)) (ha : a ≠ 0)
    (he : ∀ j ∈ S, (∑ i, a i * A.embedTail k m j (A.genericPoint k i)) = 0) :
    S.card < b := by
  let U := (A.samples (k+m)).toFilter
  let φ : (Sample b (k+m) → ℚ) →+* A.Ultra (k+m) := Germ.coeRingHom U
  have hex (i : Fin b) : ∃ f, φ f = a i :=
    Germ.inductionOn (a i) (fun f => ⟨f,rfl⟩)
  choose f hf using hex
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  have hn : ∀ᶠ w in U, f i w ≠ 0 := by
    apply Ultrafilter.eventually_not.mpr
    intro hz
    apply hi
    rw [← hf]
    exact Germ.coe_eq.mpr hz
  let z (j : Fin m) (w : Sample b (k+m)) := w.2 (j.natAdd k)
  have hdot : ∀ᶠ w in U, ∀ j : S, dot (fun l => f l w) (z j w) = 0 := by
    apply eventually_all.mpr
    intro j
    let g (l : Fin b) (w : Sample b (k+m)) := normalized (z j w) l
    have h0 : φ (∑ l, f l * g l) = 0 := by
      rw [map_sum]
      apply Eq.trans _ (he j j.property)
      apply sum_congr rfl
      intro l _
      rw [map_mul,hf,embedTail_point]
    have he' : ∀ᶠ w in U, (∑ l, f l * g l) w = 0 := Germ.coe_eq.mp h0
    filter_upwards [he',A.samples_ordered (k+m)] with w hw ho
    have hz : ((z j w) 0 : ℚ) ≠ 0 := by
      exact_mod_cast (A.valid _ _ (ho.1 (j.val.natAdd k))).2.1 0
    simp only [Finset.sum_apply,Pi.mul_apply,g,normalized,neg_div,mul_neg,
      ← mul_div_assoc,sum_neg_distrib] at hw
    simp only [div_eq_mul_inv,← sum_mul] at hw
    rw [← div_eq_mul_inv] at hw
    exact (div_eq_zero_iff.mp (neg_eq_zero.mp hw)).resolve_right hz
  obtain ⟨w,hw,hd,ho⟩ := (hn.and (hdot.and (A.samples_ordered _))).exists
  let tail (j : Fin m) := z j w
  have hin : Function.Injective tail := by
    intro i j hij
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (ho.2.1 hij)))
  have hsub : S.image tail ⊆ A.row w.1 := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact ho.1 _
  rw [← card_image_of_injective S hin]
  apply ((A.general _).subset hsub).hyperplane (fun l => f l w)
  · exact fun hz => hw (congrFun hz i)
  · intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact hd ⟨j,hj⟩

theorem independent_generic (k : ℕ) :
    IndependentOver (A.includeBase k) (A.genericPoint k) :=
  finite_conjugates _ _ (fun m => A.Ultra (k+m)) (A.embedTail k)
    (A.embedTail_base k) (A.hyperplane_samples k)

/-- Only the detection of transcendence by the chosen relative
derivations is needed at this point. -/
theorem generic_wronskian (k : ℕ) {J : Type}
    (D : J → Derivation ℚ (A.FunctionField (k+1)) (A.FunctionField (k+1)))
    (hd : ∀ x, (∀ a, D a x = 0) → ∃ p : Polynomial (A.FunctionField k),
      p ≠ 0 ∧ p.eval₂ (A.includeBase k) x = 0) :
    ∃ w : Fin b → List J, (∀ i, (w i).length ≤ i.val) ∧
      (Matrix.of (Differential.row D (A.genericPoint k) ∘ w)).det ≠ 0 :=
  (A.independent_generic k).wronskian D hd

end Erdos52.Geometry.ArrayData
