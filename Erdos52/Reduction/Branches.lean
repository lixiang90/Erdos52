module

public import Erdos52.Reduction.Recurrences
public import Erdos52.CutQFamily
public import Erdos52.CutSFamily
public import Erdos52.InteriorFamily

/-! Converting the short recurrences to the exact integer clauses in the
certificates. CutQ and CutS use the same seven-way alternative. -/
@[expose] public noncomputable section

namespace Erdos52.Reduction.Scalars
variable (p : Scalars) (N : ℝ)
set_option maxHeartbeats 2200000

theorem boundary_choice (hw : p.FiveSteps N) :
    OneHolds p.short N [CutQ.tc14_0,CutQ.tc14_1,CutQ.tc14_2,CutQ.tc14_3,
      CutQ.tc14_4,CutQ.tc14_5,CutQ.tc14_6] := by
  have h := p.weak_bound N hw
  norm_num [weak,weakStep_le,weakFee,z,σ] at h
  rcases h with h|(((((h|h)|h)|h)|h)|h)
  · refine ⟨CutQ.tc14_0,by simp,?_⟩
    norm_num [Holds,CutQ.tc14_0,value,short]
    linarith only [h]
  · refine ⟨CutQ.tc14_1,by simp,?_⟩
    norm_num [Holds,CutQ.tc14_1,value,short]
    linarith only [h]
  · refine ⟨CutQ.tc14_2,by simp,?_⟩
    norm_num [Holds,CutQ.tc14_2,value,short]
    linarith only [h]
  · refine ⟨CutQ.tc14_3,by simp,?_⟩
    norm_num [Holds,CutQ.tc14_3,value,short]
    linarith only [h]
  · refine ⟨CutQ.tc14_4,by simp,?_⟩
    norm_num [Holds,CutQ.tc14_4,value,short]
    linarith only [h]
  · refine ⟨CutQ.tc14_5,by simp,?_⟩
    norm_num [Holds,CutQ.tc14_5,value,short]
    linarith only [h]
  · refine ⟨CutQ.tc14_6,by simp,?_⟩
    norm_num [Holds,CutQ.tc14_6,value,short]
    linarith only [h]

theorem cutQ (h : p.Base N) (hw : p.FiveSteps N)
    (hq : 2 ≤ p.q) :
    CutQ.Family p.short N where
  unit := rfl
  g2 := by
    norm_num [Holds,CutQ.tg2_0,value,short]
    linarith only [h.tu]
  g9 := by
    norm_num [Holds,CutQ.tg9_0,value,short]
    linarith only [h.su]
  g10 := by
    norm_num [Holds,CutQ.tg10_0,value,short]
    linarith only [h.ga]
  g13 := by
    norm_num [Holds,CutQ.tg13_0,value,short]
    linarith only [show 2 ≤ p.t + (N-1-3*p.t-(p.s/2 + p.q/4)) from h.ta]
  g27 := by
    norm_num [Holds,CutQ.tg27_0,value,short]
    linarith only [hq]
  c14 := boundary_choice p N hw

theorem cutS (h : p.Base N) (hw : p.FiveSteps N)
    (hd : 0 ≤ p.d) (hs : 2 ≤ p.s) :
    CutS.Family p.short N where
  unit := rfl
  g2 := by
    norm_num [Holds,CutS.tg2_0,value,short]
    linarith only [h.tu]
  g5 := by
    norm_num [Holds,CutS.tg5_0,value,short]
    linarith only [h.q0]
  g10 := by
    norm_num [Holds,CutS.tg10_0,value,short]
    linarith only [h.ga]
  g13 := by
    norm_num [Holds,CutS.tg13_0,value,short]
    linarith only [show 2 ≤ p.t + (N-1-3*p.t-(p.s/2 + p.q/4)) from h.ta]
  g27 := by
    norm_num [Holds,CutS.tg27_0,value,short]
    linarith only [show 0 ≤ p.t + p.q/3 - 2*p.u from hd]
  g28 := by
    norm_num [Holds,CutS.tg28_0,value,short]
    linarith only [hs]
  c14 := boundary_choice p N hw

theorem doubleX (x : Vector) (ht : p.TwoTests N) :
    OneHolds (p.columns x) N [Interior.tc22_0,Interior.tc22_1,Interior.tc22_2,Interior.tc22_3] := by
  have h := ht.1
  norm_num [two,z₂,z,d] at h
  rw [← le_sub_iff_add_le,← le_sub_iff_add_le,← le_sub_iff_add_le,← le_sub_iff_add_le] at h
  simp only [weakStep_le] at h
  rcases h with (((h|h)|h)|h)
  · refine ⟨Interior.tc22_0,by simp,?_⟩
    norm_num [Holds,Interior.tc22_0,value,columns]
    linarith only [h]
  · refine ⟨Interior.tc22_1,by simp,?_⟩
    norm_num [Holds,Interior.tc22_1,value,columns]
    linarith only [h]
  · refine ⟨Interior.tc22_2,by simp,?_⟩
    norm_num [Holds,Interior.tc22_2,value,columns]
    linarith only [h]
  · refine ⟨Interior.tc22_3,by simp,?_⟩
    norm_num [Holds,Interior.tc22_3,value,columns]
    linarith only [h]

theorem doubleY (x : Vector) (ht : p.TwoTests N) :
    OneHolds (p.columns x) N [Interior.tc24_0,Interior.tc24_1,Interior.tc24_2] := by
  have h := ht.2
  norm_num [two,z₂,z,e] at h
  rw [← le_sub_iff_add_le,← le_sub_iff_add_le,← le_sub_iff_add_le,← le_sub_iff_add_le,
    ← le_sub_iff_add_le,← le_sub_iff_add_le] at h
  simp only [weakStep_le] at h
  rcases h with ((h|h)|h)
  · refine ⟨Interior.tc24_0,by simp,?_⟩
    norm_num [Holds,Interior.tc24_0,value,columns]
    linarith only [h]
  · refine ⟨Interior.tc24_1,by simp,?_⟩
    norm_num [Holds,Interior.tc24_1,value,columns]
    linarith only [h]
  · refine ⟨Interior.tc24_2,by simp,?_⟩
    norm_num [Holds,Interior.tc24_2,value,columns]
    linarith only [h]

end Erdos52.Reduction.Scalars
