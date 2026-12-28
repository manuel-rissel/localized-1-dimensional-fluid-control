module
public import SingleControl.Theorems.CalibrationSolution
public import SingleControl.Theorems.CalibrationMixed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the two physical data errors to strong endpoint estimates -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {K T s M : ℝ} {l : VelocityInterpolation Ω K}
  {x : H Ω} {j : Reset.Drive Ω T} {g g' : Lp (H1 Ω) 2 (time T)}
  {u v : Cone.Rough.V Ω T} {W U Z Z' : ℝ → H Ω}

/-- A single bound on the whole energy path, the strong terminal velocity
and the terminal curl. The valuation equalities guarantee that the terminal
jets are the actual endpoint velocities. -/
def PathRate (a : Cone.Rough.Solution l 1 x Z' j g' u U)
    (b : Cone.Rough.Solution l 1 x Z j g v W) (R : ℝ) : Prop :=
  ‖a.trajectory-b.trajectory‖ + ‖u-v‖ ≤ R ∧
  val Ω (strongValue Ω (U T)) = U T ∧ val Ω (strongValue Ω (W T)) = W T ∧
  ‖strongValue Ω (U T)-strongValue Ω (W T)‖ ≤ R ∧
  ‖Mesh.vorticity Ω U T-Mesh.vorticity Ω W T‖ ≤ R

private theorem stability_constant (dom : Domain Ω Γ) (hs : 0 ≤ s) (hT : s < T)
    (b : Cone.Rough.Solution l 1 x Z j g v W) (hb : Velocity T M Z) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ {Z' U : ℝ → H Ω} {g' : Lp (H1 Ω) 2 (time T)} {u : Cone.Rough.V Ω T}
      (a : Cone.Rough.Solution l 1 x Z' j g' u U) (ha : Velocity T M Z'),
      ‖a.trajectory-b.trajectory‖ + ‖u-v‖ ≤
        C*(‖ha.distanceProfile hb‖ + ‖g'-g‖) := by
  let R := max (max ‖x‖ ‖j‖) ‖g‖
  obtain ⟨C,hC,h⟩ := data_lipschitz dom zero_lt_one (hs.trans hT.le) l M R hM
  refine ⟨C,hC,?_⟩
  intro Z' U g' u a ha
  have hr : ‖x‖ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hj : ‖j‖ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hg : ‖g‖ ≤ R := le_max_right _ _
  simpa only [sub_self,norm_zero,zero_add] using! h a b ha hb hr hj hg

theorem path_first_order (dom : Domain Ω Γ) (hs : 0 ≤ s) (hT : s < T)
    (b : Cone.Rough.Solution l 1 x Z j g v W) (hb : Velocity T M Z) (hM : 0 ≤ M)
    (hf : FinalBalance l s j v W) {D F : ℝ} (hD : 0 ≤ D) (hF : 0 ≤ F) :
    ∃ R ≥ 0, ∀ {Z' U : ℝ → H Ω} {g' : Lp (H1 Ω) 2 (time T)} {u : Cone.Rough.V Ω T}
      {η : ℝ} (a : Cone.Rough.Solution l 1 x Z' j g' u U) (ha : Velocity T M Z'),
      FinalBalance l s j u U → 0 ≤ η → ‖ha.distanceProfile hb‖ ≤ D*η → ‖g'-g‖ ≤ F*η →
        PathRate a b (R*η) := by
  obtain ⟨C,hC,h⟩ := stability_constant dom hs hT b hb hM
  obtain ⟨L,hL,hl⟩ := calibration_free_lipschitz dom hs hT hf
  let P := C*(D+F)
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨max 1 L * P,by positivity,?_⟩
  intro Z' U g' u η a ha h₁ hη hd hg
  have he : ‖a.trajectory-b.trajectory‖ + ‖u-v‖ ≤ P * η :=
    (h a ha).trans ((mul_le_mul_of_nonneg_left (add_le_add hd hg) hC.le).trans_eq
      (by rw [← add_mul,← mul_assoc]))
  have ht : ‖U s-W s‖ ≤ P * η :=
    ((a.trajectory-b.trajectory).norm_coe_le_norm ⟨s,hs,hT.le⟩).trans
      ((le_add_of_nonneg_right (norm_nonneg (u-v))).trans he)
  obtain ⟨hU,hW,hv,hz⟩ := hl h₁
  have h₂ : L * ‖U s-W s‖ ≤ max 1 L * P * η :=
    (mul_le_mul (le_max_right _ _) ht (norm_nonneg _) (by positivity)).trans_eq
      (mul_assoc _ _ _).symm
  have h₃ : P * η ≤ max 1 L * P * η :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hP (le_max_left _ _)) hη
  exact ⟨he.trans h₃,hU,hW,hv.trans h₂,hz.trans h₂⟩

end SingleControl.Calibration
