module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.Rotating

/-! # Radial primitives for the core and seed vortices -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts FlowAnalysis.TestPrimitive FlowAnalysis.Cutoff
variable {b B : ℝ} {z x : Plane}

theorem radial_circular {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (R : ℝ) :
    Circular (FlowAnalysis.TestPrimitive.primitive (R^2) (fun t => g t / 2) ∘ Profile.sq) := by
  let k := FlowAnalysis.TestPrimitive.primitive (R^2) (fun t => g t / 2) ∘ Profile.sq
  have hc := hg.div_const 2
  have hk : ContDiff ℝ ∞ k := (primitive_contDiff hc _).comp Seed.sq_smooth
  have hd := (primitive_contDiff hc (R^2)).differentiable (by simp)
  have h₁ : Moments.part (1,0) k = (g ∘ Profile.sq) * Prod.fst := by
    funext x
    unfold k
    rw [Seed.radial_part hd,FlowAnalysis.TestPrimitive.primitive_deriv hc.continuous]
    simp
    ring
  have h₂ : Moments.part (0,1) k = (g ∘ Profile.sq) * Prod.snd := by
    funext x
    unfold k
    rw [Seed.radial_part hd,FlowAnalysis.TestPrimitive.primitive_deriv hc.continuous]
    simp
    ring
  let L (t : ℝ) := 2*g t + 2*t*deriv g t
  have hL : ContDiff ℝ ∞ L := (contDiff_const.mul hg).add
    ((contDiff_const.mul contDiff_id).mul (contDiff_infty_iff_deriv.mp hg).2)
  have he : Moments.lap k = L ∘ Profile.sq := by
    have h := hg.comp Seed.sq_smooth
    rw [Moments.lap,h₁,h₂,Moments.part_mul _ h contDiff_fst,Moments.part_mul _ h contDiff_snd]
    funext x
    simp only [Pi.add_apply,Pi.mul_apply,Seed.radial_part (hg.differentiable (by simp)),Function.comp_apply]
    simp [Moments.part,Profile.sq,L,(hasFDerivAt_fst (𝕜 := ℝ) (p := x)).fderiv,
      (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fderiv]
    ring
  have hj (x : Plane) : fderiv ℝ (Moments.lap k) x (J x) = 0 := by
    change Moments.part (J x) (Moments.lap k) x = 0
    rw [he,Seed.radial_part (hL.differentiable (by simp))]
    simp only [J]
    ring
  refine ⟨hk,?_,fun x => ?_⟩
  · funext x
    have hf : Extension.field k x = g (Profile.sq x) • J x := by
      change (-(Moments.part (0,1) k x),Moments.part (1,0) k x) = _
      rw [h₁,h₂]
      simp [J]
    change fderiv ℝ (Moments.lap k) x (Extension.field k x) = 0
    rw [hf,map_smul,hj,smul_zero]
  · change fderiv ℝ (planarLap k) x (J x) = 0
    rw [Shifts.lap_eq k hk]
    exact hj x

theorem core_circular (hb : 0 < b) (hB : b < B) : Circular (coreStream b B) :=
  radial_circular (Profile.smooth_core hb hB) B

theorem seed_circular (R : ℝ) : Circular (Seed.stream R) :=
  radial_circular (seedCoefficient_contDiff R) R

theorem core_rigid (hb : 0 < b) (hB : b < B) (hx : Profile.sq (x-z) < b^2) :
    RigidAt (move (coreStream b B) z) z x := by
  have hc : Continuous (fun y : Plane => Profile.sq (y-z)) :=
    Seed.sq_smooth.continuous.comp (continuous_id.sub continuous_const)
  filter_upwards [(hc.continuousAt (x := x)).eventually (gt_mem_nhds hx)] with y hy
  have hcut : Profile.coreCut b B (Profile.sq (y-z)) = 1 :=
    ControlFoundations.RadialCutoffs.χ_one hB (Real.sqrt_le_iff.mpr ⟨hb.le,hy.le⟩)
  rw [translated_field (core_smooth hb hB), core_field hb hB]
  simp [Profile.spin,hcut,J]

end Planar.Interior.Passage
