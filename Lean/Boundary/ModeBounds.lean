module
public import Boundary.ModeSystem

/-!
# Energy estimates on the physical velocity spaces

The same force and initial datum are used at every truncation. The
velocity bound and the time-integrated enstrophy bound are independent
of the finite set of modes.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary.ModeSystem
open Set MeasureTheory Spatial Filter
open scoped InnerProductSpace
variable {Ω Γ : Set Plane} {K ν T : ℝ} {h : Domain Ω Γ} {m : DirichletModes Ω}
  {l : VelocityInterpolation Ω K} {s : Finset m.ι}
  (A : ModeSystem h m l ν s) (x : H Ω)
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

def loadNorm (F : Lp (H Ω) 2 τ) := ∫ t in (0:ℝ)..T, ‖F t‖

theorem loadNorm_nonneg (F : Lp (H Ω) 2 τ) (hT : 0 ≤ T) : 0 ≤ loadNorm F :=
  intervalIntegral.integral_nonneg hT (fun _ _ => norm_nonneg _)

set_option maxHeartbeats 1200000 in
theorem trajectory (F : Lp (H Ω) 2 τ) (hT : 0 ≤ T) (hν : 0 < ν) :
    ∃ (u : (A.system.projected A.j x F).EnergySolution T) (U : Lp (X Ω) 2 τ),
      (⇑U =ᵐ[τ] fun t => A.jet (u.u t)) ∧
      (∀ᵐ t ∂τ, ‖val Ω (U t)‖ ≤ ‖x‖ + 2 * loadNorm F) ∧
      ‖(curl Ω).compLpL 2 τ U‖ ≤ √((‖x‖^2/2 + loadNorm F * (‖x‖ + 2 * loadNorm F))/ν) := by
  have hf := Lp.memLp F
  obtain ⟨u⟩ := A.system.exists_projected A.j x F hT hf
  have hw : MemLp u.u 2 τ :=
    (memLp_two_iff_integrable_sq_norm (u.continuous.aestronglyMeasurable measurableSet_Icc)).mpr
      (u.continuous.norm.pow 2).integrableOn_Icc
  have hu : MemLp (fun t => A.jet (u.u t)) 2 τ := hw.continuousLinearMap_comp A.jet
  let U := hu.toLp _
  have he : ⇑U =ᵐ[τ] fun t => A.jet (u.u t) := hu.coeFn_toLp
  refine ⟨u,U,he,?_,?_⟩
  · filter_upwards [he,ae_restrict_mem measurableSet_Icc] with t ht hm
    rw [ht,A.value]
    exact A.system.projected_bound A.j x F hT hf u t hm
  · apply A.system.projected_dissipation A.j x F hT hf u hν
    filter_upwards [he,(curl Ω).coeFn_compLpL U] with t ht hc'
    rw [hc',ht,A.diffusion,real_inner_self_eq_norm_sq]

end LocalizedBoundary.ModeSystem
