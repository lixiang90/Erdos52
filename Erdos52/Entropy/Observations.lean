module

public import Erdos52.Entropy.Increments

/-! An experiment for a fixed length only needs finitely many
marginals. Their normalized entropies and conditional information enter
the first limit. The length goes to infinity afterwards. -/
@[expose] public noncomputable section
namespace Erdos52.Information
open Filter Topology

/-- Z,W are single draws, U,V the long sums, M the fixed noise.
The equalities identify the marginal entropies in units of ℓ.
Different lengths may use different finite spaces. -/
structure Observation (H G I : ℕ → ℝ) (m : ℕ) where
  Ω : Type
  E : Type
  Label : Type
  [finite : Fintype Ω]
  [group : AddCommGroup E]
  μ : Law Ω
  positive : ∀ i, 0 < μ.prob i
  R : Ω → Label
  U : Ω → E
  V : Ω → E
  Z : Ω → E
  W : Ω → E
  M : Ω → E
  ℓ : ℝ
  scale : 0 < ℓ
  single : μ.Factors U Z R
  fresh : μ.Factors (pair U Z) W R
  fixed : μ.Factors U M R
  fixed' : μ.Factors (pair U Z) M R
  copies : μ.Factors U V R
  noise : μ.Factors (pair U V) (pair Z M) R
  u : μ.cond U R = H m * ℓ
  v : μ.cond V R = H m * ℓ
  uz : μ.cond (U+Z) R = H (m+1) * ℓ
  uw : μ.cond (U+W) R = H (m+1) * ℓ
  uzw : μ.cond (U+Z+W) R = H (m+2) * ℓ
  uv : μ.cond (U+V) R = H (2*m) * ℓ
  um : μ.cond (U+M) R = G m * ℓ
  mv : μ.cond (M+V) R = G m * ℓ
  uzm : μ.cond (U+Z+M) R = G (m+1) * ℓ
  total : μ.cond (Z+M+(U+V)) R = G (2*m+1) * ℓ
  info : μ.cond Z (pair (Z+M) R) - μ.cond Z (pair (Z+U) (pair (Z+M) R)) = I m * ℓ

structure SlopeBounds (H G I : ℕ → ℝ) (m : ℕ) : Prop where
  inc : H m ≤ H (m+1)
  mono : H (m+2) - H (m+1) ≤ H (m+1) - H m
  fixed : H m ≤ G m
  offset : G (m+1) - H (m+1) ≤ G m - H m
  nonneg : 0 ≤ I m
  upper : I m ≤ H (m+1) + G m - G (2*m+1) - 2 * H m + H (2*m)

theorem Observation.bounds {H G I : ℕ → ℝ} {m : ℕ} (o : Observation H G I m) :
    SlopeBounds H G I m := by
  let _ := o.finite
  let _ := o.group
  constructor
  · apply le_of_mul_le_mul_right _ o.scale
    rw [← o.u,← o.uz]
    exact o.μ.sum_mono _ _ _ o.positive o.single
  · apply le_of_mul_le_mul_right _ o.scale
    rw [sub_mul,sub_mul]
    have h := o.μ.diminishing _ _ _ _ o.positive o.single o.fresh
    rw [o.uzw,o.uw,o.uz,o.u] at h
    exact h
  · apply le_of_mul_le_mul_right _ o.scale
    rw [← o.u,← o.um]
    exact o.μ.sum_mono _ _ _ o.positive o.fixed
  · apply le_of_mul_le_mul_right _ o.scale
    rw [sub_mul,sub_mul]
    have h := o.μ.diminishing _ _ _ _ o.positive o.single o.fixed'
    rw [o.uzm,o.um,o.uz,o.u] at h
    linarith only [h]
  · apply le_of_mul_le_mul_right _ o.scale
    rw [zero_mul,← o.info]
    exact sub_nonneg.mpr (o.μ.cond_mono _ o.positive (fun _ _ e => (Prod.mk.inj e).2))
  · apply le_of_mul_le_mul_right _ o.scale
    have h := o.μ.independent_absorption o.Z o.M o.U o.V o.R o.positive o.copies o.noise
    rw [o.info,add_comm o.Z o.U,o.uz,o.mv,o.total,o.u,o.v,o.uv] at h
    linarith only [h]

/-- Section 3.2, with no monotonicity or absorption hypothesis on
the limit profiles. The finite realizations are required only
eventually for each fixed m. -/
theorem long_observation {H G I : ℕ → ℝ} {h g i : ℕ → ℕ → ℝ}
    (he : ∀ m, ∀ᶠ n in atTop, Nonempty (Observation (h n) (g n) (i n) m))
    (hh : ∀ m, Tendsto (fun n => h n m) atTop (𝓝 (H m)))
    (hg : ∀ m, Tendsto (fun n => g n m) atTop (𝓝 (G m)))
    (hi : ∀ m, Tendsto (fun n => i n m) atTop (𝓝 (I m))) :
    Tendsto I atTop (𝓝 0) := by
  have hb (m) : ∀ᶠ n in atTop, SlopeBounds (h n) (g n) (i n) m :=
    (he m).mono (fun _ o => o.elim Observation.bounds)
  apply absorption_limit H G
  · apply antitone_nat_of_succ_le
    intro m
    exact le_of_tendsto_of_tendsto ((hh (m+2)).sub (hh (m+1)))
      ((hh (m+1)).sub (hh m)) ((hb m).mono (fun _ b => b.mono))
  · exact fun m => le_of_tendsto_of_tendsto (hh m) (hh (m+1))
      ((hb m).mono (fun _ b => b.inc))
  · apply antitone_nat_of_succ_le
    intro m
    exact le_of_tendsto_of_tendsto ((hg (m+1)).sub (hh (m+1)))
      ((hg m).sub (hh m)) ((hb m).mono (fun _ b => b.offset))
  · exact fun m => le_of_tendsto_of_tendsto (hh m) (hg m)
      ((hb m).mono (fun _ b => b.fixed))
  · exact fun m => ge_of_tendsto (hi m) ((hb m).mono (fun _ b => b.nonneg))
  · intro m
    have ht := ((((hh (m+1)).add (hg m)).sub (hg (2*m+1))).sub
      ((hh m).const_mul 2)).add (hh (2*m))
    exact le_of_tendsto_of_tendsto (hi m) ht ((hb m).mono (fun _ b => b.upper))

end Erdos52.Information
