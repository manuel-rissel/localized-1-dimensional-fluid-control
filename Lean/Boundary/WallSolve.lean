module
public import Boundary.WallPath
public import Boundary.VorticityLift
import PDE.Analysis.MeasureTheory.Lp.Continuous

/-!
# Drift and diffusion with a prescribed wall value

Subtract the smooth lift a(t)ζ. The gradient of the Dirichlet solution of
Δψ = ζ expresses the time derivative of the lift as a divergence. Thus the
remaining problem has homogeneous trace and a square integrable flux.
Adding the lift back cancels this flux correction in the weak equation.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial MeasureTheory
open scoped InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {S : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)

private theorem lift_graph_add (l : VorticityLift c) {z : Scalar Ω} {G : H Ω}
    (hg : DirichletGraph z G) (d : ℝ) :
    LiftGraph (z + d • l.value) (G + d • gradTest Ω l.ζ l.smooth l.compact)
      (fun y => d * l.ζ y) := by
  let L := gradTest Ω l.ζ l.smooth l.compact
  refine ⟨contDiff_const.mul l.smooth,z,G,hg,?_,?_⟩
  · filter_upwards [Lp.coeFn_add z (d • l.value),Lp.coeFn_smul d l.value,l.value_ae]
      with y hy hs he
    rw [hy,Pi.add_apply,hs,Pi.smul_apply,he,smul_eq_mul]
  · filter_upwards [Lp.coeFn_add G (d • L),Lp.coeFn_smul d L,
      gradTest_ae Ω l.ζ l.smooth l.compact] with y hy hs he
    change L y = gradient l.ζ y at he
    change (G + d • L : H Ω) y = G y + gradient (d • l.ζ) y
    rw [hy,Pi.add_apply,hs,Pi.smul_apply,he]
    congr 1
    change d • gradMap (fderiv ℝ l.ζ y) = gradMap (fderiv ℝ (d • l.ζ) y)
    rw [fderiv_const_smul (l.smooth.differentiable (by simp) y),map_smul]

omit spatialPair in
private theorem negative_lift_flux {z ψ : Scalar Ω} {B : H Ω} (hp : WeakPoisson z ψ B)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    WeakFlux S (fun t => -(a t • z)) (fun t => deriv a t • B) := by
  intro q t _
  have he := intervalIntegral.integral_deriv_eq_sub (a := 0) (b := t)
    (fun t _ => ha.differentiable (by simp) t)
    ((ha.continuous_deriv (by simp)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_smul_const,he,real_inner_smul_right,hp.equation,
    inner_sub_right,inner_neg_right,inner_neg_right,real_inner_smul_right,real_inner_smul_right]
  ring

theorem Domain.wall_solution (h : Domain Ω Γ) (l : VorticityLift c)
    {κ : ℝ} (hk : 0 < κ) (hS : 0 < S) (D : ℝ → Scalar Ω →L[ℝ] H Ω)
    (hm : MemLp D 2 τ) (hd : ∀ᵐ t ∂τ, DriftMultiplier (D t))
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (h0 : a 0 = 0) (x : Scalar Ω) :
    ∃ z W, WallPath κ S D z W (fun t y => a t * l.ζ y) ∧ z 0 = x := by
  obtain ⟨B,_,hB⟩ := weak_poisson_compact h.isOpen h.bounded
  obtain ⟨ψ,hψ⟩ := hB l.value
  let v := fun t => a t • l.value
  let L := fun t => a t • gradTest Ω l.ζ l.smooth l.compact
  let P := fun t => deriv a t • B l.value
  have hv : ContinuousOn v (Icc 0 S) := (ha.continuous.smul continuous_const).continuousOn
  have hmem (Y : ℝ → H Ω) (hY : Continuous Y) : MemLp Y 2 τ :=
    ContinuousOn.memLp_of_subset_isCompact hY.continuousOn isCompact_Icc measurableSet_Icc
      (Subset.refl _)
  have hL := hmem L (ha.continuous.smul continuous_const)
  have hP := hmem P ((ha.continuous_deriv (by simp)).smul continuous_const)
  let F := fun t => D t (v t) - κ • L t + P t
  have hf : MemLp F 2 τ := ((drift_memLp hm hv).sub (hL.const_smul κ)).add hP
  obtain ⟨J,hj,p,hp⟩ := h.drift_heat hk hS F hf D hm x
  refine ⟨fun t => p.z t + v t,fun t => p.G t + L t,
    ⟨p.continuous.add hv,?_,p.dissipation.add hL,hd,hm,?_⟩,?_⟩
  · filter_upwards [p.gradient] with t ht using lift_graph_add l ht (a t)
  · have he := p.equation.sub (negative_lift_flux hψ ha)
      (hj.sub (p.dissipation.const_smul κ)) hP
    intro q t ht
    have hq := he q t ht
    simp only [Pi.sub_apply,sub_neg_eq_add] at hq
    refine hq.trans (congrArg (fun Y => ⟪testGrad Ω q,Y⟫_ℝ) (intervalIntegral.integral_congr ?_))
    rw [uIcc_of_le ht.1]
    intro r hr
    change J r - κ • p.G r - P r = D r (p.z r + v r) - κ • (p.G r + L r)
    rw [hp r (Icc_subset_Icc_right ht.2 hr),map_add,smul_add]
    unfold F
    abel
  · simp [p.initial,v,h0]

end LocalizedBoundary
