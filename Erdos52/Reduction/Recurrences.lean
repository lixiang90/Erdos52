module

public import Erdos52.Reduction.Limits

/-! Parameters in the paper, and the two kinds of short recurrences
used before invoking any single-term rows. -/
@[expose] public noncomputable section
namespace Erdos52.Reduction

structure Scalars where
  t : ℝ
  u : ℝ
  s : ℝ
  v : ℝ
  q : ℝ
  gA : ℝ
  gB : ℝ

namespace Scalars
variable (p : Scalars) (N : ℝ)

def z := N - 2*p.t
def z₂ := 2*p.z N - 1 - p.s
def σ := p.s/2 + p.q/4
def Δ := N - 1 - 3*p.t - p.σ
def d := p.t + p.q/3 - 2*p.u
def e := p.s + p.q/3 - 2*p.v

structure Base : Prop where
  u0 : 0 ≤ p.u
  tu : 3*p.u ≤ 2*p.t
  s0 : 0 ≤ p.s
  s2 : p.s ≤ 2
  q0 : 0 ≤ p.q
  q2 : p.q ≤ 2
  slack : 0 ≤ p.Δ N
  m : 2 ≤ p.t + p.u/2
  su : 3*p.u ≤ 2*p.s
  ga : p.gA ≤ p.t + p.u/2 - 2
  ta : 2 ≤ p.t + p.Δ N

structure Second : Prop where
  sb : 2*p.u ≤ p.s + p.Δ N
  v0 : 0 ≤ p.v
  sv : 3*p.v ≤ 2*p.s
  c : 2*p.u ≤ p.s + p.v/2
  gb : p.gB ≤ p.s + p.v/2 - 2*p.u
  e0 : 0 ≤ p.e

def short : Vector
  | 0 => 1 | 1 => p.gA | 2 => p.q | 3 => p.s | 4 => p.t | 5 => p.u | _ => 0

def columns (x : Vector) : Vector
  | 0 => 1 | 147 => p.gA | 148 => p.gB | 149 => p.q | 150 => p.s
  | 151 => p.t | 152 => p.u | 153 => p.v | i => x i

theorem columns_limit {v : ℕ → Vector} {x : Vector} (h : Limit v x) :
    Limit (fun n => p.columns (v n)) (p.columns x) := by
  intro i
  by_cases hi : i ∈ ([0,147,148,149,150,151,152,153] : List ℕ)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact tendsto_const_nhds
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    have eq (y) : p.columns y i = y i := by
      unfold columns
      split <;> grind
    simp_rw [eq]
    exact h i

def weakStep (x a b fee : ℝ) := min (x+a) b - fee

theorem weakStep_le (x a b fee cap : ℝ) :
    weakStep x a b fee ≤ cap ↔ x ≤ cap + fee - a ∨ b ≤ cap + fee := by
  rw [weakStep,sub_le_iff_le_add,min_le_iff,← le_sub_iff_add_le]

def weakFee (i : ℕ) := (p.z N-2)/6 + 9/2*p.gA + 7/6*i*p.gA

def weak : ℕ → ℝ
  | 0 => 0
  | i+1 => weakStep (weak i) (3-p.t) (2+p.t-p.gA) (p.weakFee N i)

/-- Only active steps through index four are needed. The inequality here
uses the first branch of the max in (7.1) and the F⁰ fee at k = 7. -/
def FiveSteps : Prop :=
  4*p.gA < 1 → ∃ E d q : ℕ → ℝ,
    0 ≤ E 0 ∧ d 4 ≤ d 5 ∧ E 5 + d 5 ≤ p.z N - p.σ - 1 + 10*p.gA ∧
    ∀ i : ℕ, i ≤ 4 → d i ≤ i*p.gA ∧ q i ≤ p.gA ∧
      min (E i + (3-p.t)) (2+p.t-p.gA) + p.gA - d i - E (i+1) ≤
        (p.z N - 2 + d i)/6 + (1-1/6)*p.gA + (7/2+1+1/6)*q i

theorem weak_bound (h : p.FiveSteps N) :
    1 ≤ 4*p.gA ∨ p.weak N 5 ≤ p.z N - p.σ - 1 + 6*p.gA := by
  rcases le_or_gt 1 (4*p.gA) with h0|h0
  · exact Or.inl h0
  right
  obtain ⟨E,d,q,hE,hd,he,step⟩ := h h0
  have improve (i : ℕ) (hi : i ≤ 4) (ih : p.weak N i ≤ E i) :
      p.weak N (i+1) + 7/6*((i:ℝ)*p.gA - d i) ≤ E (i+1) := by
    obtain ⟨_,hq,hf⟩ := step i hi
    have hm := min_le_min (add_le_add_left ih (3-p.t)) (le_refl (2+p.t-p.gA))
    rw [weak,weakStep,weakFee]
    linarith only [hm,hf,hq]
  have aux (i : ℕ) (hi : i ≤ 4) : p.weak N i ≤ E i := by
    induction i with
    | zero => exact hE
    | succ i ih =>
      have hl : i ≤ 4 := by omega
      linarith only [improve i hl (ih hl),(step i hl).1]
  have hf := improve 4 le_rfl (aux 4 le_rfl)
  have hd' := (step 4 le_rfl).1
  norm_num at hf hd'
  linarith only [hf,hd,he,hd']

/-- First switch at step r. The fee uses k₀ up to step s, then k₀+1.
The branch with a minimum is used precisely when i < r. -/
def two (T L G : ℝ) (r s k₀ : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 =>
    let k : ℝ := if i < s then k₀ else k₀+1
    let fee := (p.z₂ N - 2 - L + i*G)/(k-1) + (1+k/2)*G
    let x := two T L G r s k₀ i
    if i < r then weakStep x (2+2*L-T) (2+L+p.s-G) (fee+i*G)
    else x + (T-G-fee-2*i*G)

def TwoTests : Prop :=
  p.two N p.t p.u p.d 3 3 9 7 ≤ p.z₂ N - p.t + p.u + 7*p.d ∧
  p.two N p.s p.v p.e 2 4 11 8 ≤ p.z₂ N - p.s + p.v + 8*p.e

end Scalars
end Erdos52.Reduction
