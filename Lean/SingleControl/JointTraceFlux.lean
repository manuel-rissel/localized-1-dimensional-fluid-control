module
public import SingleControl.JointTraceProbes

/-! # The three affine boundary moments with the arclength factor -/
@[expose] public noncomputable section
namespace SingleControl.InteriorBridge.Joint
open Metric Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Tests
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ D : Set Plane} {ι : Type} {x : ι → Plane} {r : ℝ}

variable {v : Plane → ℝ} {p : Four} {G : WallGeometry Ω}

def flux (p : Four) (v : Plane → ℝ) (x : Plane) : Plane :=
  (p.eval x * fderiv ℝ v x (1,0) - v x * p.first,
   p.eval x * fderiv ℝ v x (0,1) - v x * p.second)

theorem smooth_flux (p : Four) (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (flux p v) := by
  have hd := hv.fderiv_right (m := ∞) (by simp)
  have hp := p.smooth_eval
  unfold flux
  fun_prop

theorem div_flux (hp : p.radial = 0) (hv : ContDiff ℝ ∞ v) (x : Plane) :
    Green.div (flux p v) x = p.eval x * planarLap v x := by
  have ha := (p.smooth_eval.differentiable (by simp) x).hasFDerivAt
  have hb := (hv.differentiable (by simp) x).hasFDerivAt
  have hd := ((hv.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have he : HasFDerivAt (flux p v) _ x :=
    ((ha.mul (hd.clm_apply (hasFDerivAt_const (1,0) x))).sub (hb.mul_const p.first)).prodMk
      ((ha.mul (hd.clm_apply (hasFDerivAt_const (0,1) x))).sub (hb.mul_const p.second))
  rw [Green.div,he.fderiv]
  simp [planarLap,p.derivative,Four.rigid,hp]
  ring

def weight (G : WallGeometry Ω) (p : Four) (t : WallParameter) : ℝ :=
  p.eval (G.γ t.val) * G.speed t

theorem weight_mem (G : WallGeometry Ω) (p : Four) :
    MemLp (weight G p) 2 angularMeasure := by
  have h : Continuous (weight G p) :=
    (p.smooth_eval.continuous.comp (G.regular.continuous.comp continuous_subtype_val)).mul
      G.speed_continuous
  exact h.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def affineTrace (G : WallGeometry Ω) (p : Four) : WallL2 := (weight_mem G p).toLp _

theorem wall_flux (G : WallGeometry Ω) (p : Four) (hz : ∀ x ∈ frontier Ω, v x = 0)
    (t : WallParameter) : Transit.area (flux p v (G.γ t.val)) (deriv G.γ t.val) =
      weight G p t * G.normalDerivative v t := by
  rw [flux,hz _ (G.onWall _),weight,WallGeometry.normalDerivative]
  have hs := G.speed_pos t
  field_simp
  simp [Transit.area,Transit.dot,Extension.field]
  ring

end SingleControl.InteriorBridge.Joint

