module

public import Planar.InteriorProof.TimeDifferences

/-! # The quadratic remainder in the shifted Euler equation -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {s S h : ℝ} {Y : Motion Ω} {dom : Domain Ω Γ}

theorem selfAdvection_sub (Q P : Data Ω) :
    selfAdvection (P-Q) = selfAdvection P + selfAdvection Q - linearized Q P := by
  change (P.2.2.1-Q.2.2.1) (P.1-Q.1) = _
  rw [sub_apply,map_sub,map_sub]
  unfold selfAdvection linearized
  abel

theorem defect_zero (Q P : Data Ω) (r : Scalar Ω) :
    defect 0 Q P r = -linearized Q P - r := by rw [defect,zero_smul,zero_sub]

theorem hom_smul (a : ℝ) (Q P : Data Ω) (r : Scalar Ω) :
    defect 0 Q (a • P) (a • r) = a • defect 0 Q P r := by
  simp only [defect_zero,linearized,Prod.smul_fst,Prod.smul_snd,map_smul,smul_apply,
    smul_sub,smul_neg,smul_add]

theorem difference_equation (Q P : Data Ω) :
    defect 0 Q (P-Q) (-selfAdvection P - (-selfAdvection Q)) =
      selfAdvection (P-Q) := by
  rw [defect_zero,selfAdvection_sub]
  change -((Q.2.2.1 (P.1-Q.1)) + (P.2.2.1-Q.2.2.1) Q.1) - _ = _
  rw [sub_apply,map_sub]
  unfold selfAdvection linearized
  abel

theorem shifted_equation (hy : Unforced dom Y) (hs : SteadyDifference Y s) (t : ℝ) :
    defect 0 (Y.q t) (Y.q (t-s)) (Y.r (t-s)) = Y.r t := by
  have he := hs t
  rw [selfAdvection_sub] at he
  rw [defect_zero,(hy _).2,(hy t).2,← sub_eq_zero.mp he]
  abel

def errorAt (Y : Motion Ω) (s h t : ℝ) :=
  Y.r t + (t-s) • ((Y.q (t+h) - Y.q t).2.2.1 (average Y h t)) - average Y h t

theorem variation_error (hy : Unforced dom Y) (hs : SteadyDifference Y s)
    (hh : h ≠ 0) (t : ℝ) :
    defect 0 (Y.q t) ((variation Y s h).q t) ((variation Y s h).r t) = errorAt Y s h t := by
  let Q := h⁻¹ • (Y.q (t+h) - Y.q t)
  let r := h⁻¹ • (Y.r (t+h) - Y.r t)
  have hr : defect 0 (Y.q t) Q r = (Y.q (t+h) - Y.q t).2.2.1 (average Y h t) := by
    unfold Q r
    rw [hom_smul,(hy (t+h)).2,(hy t).2,difference_equation,← average_eq Y hh]
    exact (map_smul (Y.q (t+h)-Y.q t).2.2.1 h⁻¹ ((Y.q (t+h)).1 - (Y.q t).1)).symm
  have he (P : Data Ω) (d e : Scalar Ω) :
      defect 0 (Y.q t) P (d+e) = defect 0 (Y.q t) P d - e := by
    rw [defect_zero,defect_zero,sub_add_eq_sub_sub]
  change defect 0 (Y.q t) (Y.q (t-s) + (t-s) • Q) (Y.r (t-s) + ((t-s) • r +
    h⁻¹ • ((Y.q (t+h)).1 - (Y.q t).1))) = _
  rw [average_eq Y hh,← add_assoc,he,defect_add_smul,shifted_equation hy hs,hr]
  rfl

theorem error_small (Y : Motion Ω) (s S : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ t ∈ Icc s S, ‖errorAt Y s h t‖ < ε := by
  apply uniform_lt isCompact_Icc (f := fun h t => ‖errorAt Y s h t‖)
  · have hn : Continuous (fun p : ℝ × ℝ => Y.q (p.2+p.1) - Y.q p.2) :=
      (Y.cont.comp (continuous_snd.add continuous_fst)).sub (Y.cont.comp continuous_snd)
    have hc : Continuous (fun p : ℝ × ℝ => p.2 - s) := continuous_snd.sub continuous_const
    exact (((Y.slope.comp continuous_snd).add
      (hc.smul (hn.snd.snd.fst.clm_apply (average_continuous Y)))).sub (average_continuous Y)).norm
  · intro t _
    rw [errorAt,average_zero,add_zero,sub_self]
    change ‖Y.r t + (t-s) • ((0 : Scalar Ω →L[ℝ] Scalar Ω) (Y.r t)) - Y.r t‖ < ε
    rwa [zero_apply,smul_zero,add_zero,sub_self,norm_zero]

end Planar.Interior.Passage
