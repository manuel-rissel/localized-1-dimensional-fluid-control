module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.WallData.Zero
public import Planar.ArcProof.WallOrbit
public import Boundary.StreamExtrema

/-! # Normal flux and the intrinsic meaning of the wall data -/

@[expose] public noncomputable section
namespace Planar.WallData
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Planar.FreeControl
open scoped ENNReal
variable {dom : Domain Ω Γ} {ν T t : ℝ} {F : ℝ → H Ω}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {Q : Type*} [TopologicalSpace Q] {P : Type*} [TopologicalSpace P]

variable {ψ : Plane → ℝ}
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

open Planar.ArcControl
variable {x : Plane} {f g q : Plane → ℝ}

theorem connected (dom : Domain Ω Γ) : IsPreconnected (frontier Ω) := by
  obtain ⟨γ,hγ,hwall⟩ := dom.wall_curve
  exact hwall ▸ isPreconnected_range hγ.continuous

theorem wall_nonempty (dom : Domain Ω Γ) : (frontier Ω).Nonempty := by
  obtain ⟨γ,_,hγ⟩ := dom.wall_curve
  exact hγ ▸ range_nonempty γ

def normal (dom : Domain Ω Γ) (ψ : Plane → ℝ) (x : Plane) :=
  ⟪WallDepth.wallNormal dom x, stream ψ x⟫_ℝ

theorem gradient_pair (f : Plane → ℝ) (x v : Plane) :
    ⟪vector v,gradient f x⟫_ℝ = fderiv ℝ f x v := by
  rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates (fderiv ℝ f x) v]
  simp [PiLp.inner_apply,Fin.sum_univ_two,vector,mul_comm]

theorem normal_deriv (w : WallMotion dom) (h : ContDiff ℝ ∞ ψ) (hx : x ∈ frontier Ω)
    (t : ℝ) :
    HasDerivAt (ψ ∘ w.path x) (-normal dom ψ (w.path x t)) t := by
  have he := (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (w.curve x t)
  convert he using 1
  rw [← gradient_pair,w.vector_field (w.on_wall hx t),(w.wall _ (w.on_wall hx t)).2,
    normal,stream,Function.comp_apply,inner_turn,neg_neg]

theorem normal_eq (dom : Domain Ω Γ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : EqOn f g (frontier Ω)) :
    EqOn (normal dom f) (normal dom g) (frontier Ω) := by
  obtain ⟨w⟩ := WallMotion.exists_motion dom
  intro x hx
  have h : f ∘ w.path x = g ∘ w.path x := funext fun t => he (w.on_wall hx t)
  have ha := normal_deriv w hf hx 0
  rw [h] at ha
  simpa only [w.path_zero,neg_inj] using ha.unique (normal_deriv w hg hx 0)

theorem same_primitive (dom : Domain Ω Γ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : EqOn (normal dom f) (normal dom g) (frontier Ω)) :
    ∃ c : ℝ, ∀ x ∈ frontier Ω, f x - g x = c := by
  obtain ⟨w⟩ := WallMotion.exists_motion dom
  obtain ⟨x,hx⟩ := wall_nonempty dom
  refine ⟨f x-g x,fun y hy => ?_⟩
  obtain ⟨t,rfl⟩ := w.transitive (connected dom) hx hy
  have hd (s : ℝ) : HasDerivAt (fun r => f (w.path x r)-g (w.path x r)) 0 s := by
    have hh := (normal_deriv w hf hx s).sub (normal_deriv w hg hx s)
    rw [he (w.on_wall hx s),sub_self] at hh
    exact hh
  simpa only [w.path_zero] using is_const_of_deriv_eq_zero
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- Equal classical normal velocities give the same weak flux against
every gradient. This includes normal velocities that change sign. -/
theorem same_normal (dom : Domain Ω Γ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : EqOn (normal dom f) (normal dom g) (frontier Ω)) :
    (jet dom hf).val 0 - (jet dom hg).val 0 ∈ Solenoidal Ω := by
  obtain ⟨c,hc⟩ := same_primitive dom hf hg he
  let u (x : Plane) := f x - g x - c
  have hu : ContDiff ℝ ∞ u := (hf.sub hg).sub contDiff_const
  have h₀ (x : Plane) (hx : x ∈ frontier Ω) : u x = 0 := sub_eq_zero.mpr (hc x hx)
  let V := read dom (smooth_gradient hu).continuous
  have hV : ⇑V =ᵐ[μΩ] gradient u := read_ae dom (smooth_gradient hu).continuous
  have h := smooth_zero dom hu h₀ (read_ae dom hu.continuous) hV
  have h₁ (x : Plane) : gradient u x = gradient f x - gradient g x := by
    rw [← sub_gradient hf hg]
    change gradMap (fderiv ℝ (fun y => (f-g) y-c) x) = gradMap (fderiv ℝ (f-g) x)
    rw [fderiv_sub_const]
  have h₂ : (jet dom hf).val 0 - (jet dom hg).val 0 = turnField Ω V := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub ((jet dom hf).val 0) ((jet dom hg).val 0),
      jet_value dom hf,jet_value dom hg,turnField_ae V,hV] with x ha hb hc hd hv
    rw [ha,Pi.sub_apply,hb,hc,hd,hv,h₁,map_sub]
    rfl
  rw [h₂]
  exact h.zeroTrace.tangent

end Planar.WallData
