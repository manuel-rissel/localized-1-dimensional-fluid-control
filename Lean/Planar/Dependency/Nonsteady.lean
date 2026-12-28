module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Dependency.Setup
public import Planar.TwoDisk.Advection
public import FlowAnalysis.LinearizedEulerReconstruction

/-! # The moving centre calculation for the three-vortex construction -/
@[expose] public noncomputable section
namespace Planar.Dependency
open Set Filter MeasureTheory LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Shifts Planar.Interior.TwoDisk
open FlowAnalysis.GlobalBackgroundEvolution (timeDerivative timeDerivative_contDiff
  hasDerivAt_timeDerivative timeDerivative_tsupport_subset)
open FlowAnalysis.GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open FlowAnalysis.PhysicalStress (divergence)
open Passage (J phase_norm dt_deriv)
open scoped Topology ContDiff
local notation "χ" => Complex.equivRealProdCLM
set_option maxHeartbeats 1000000

variable {O : Set Plane} {m n : ℂ} {b R L : ℝ} {A M C : Plane → Plane}
variable (h : Setup O m n b R L 1 1 A M C)

/-- Rigid rotation of the two inner vortices in the fixed chart. -/
def turning (v : Plane → Plane) (t : ℝ) := TwoDisk.rotate 0 (phase t) v

/-- The negative initial time derivative of the Euler return. -/
def reaction (v : Plane → Plane) := (-1:ℝ) • timeDerivative (turning v) 0

include h

theorem pair_core : Core (M+C) m R 1 := by
  apply h.rigidM.congr
  intro x hx
  have hx' := subdisk_same h.geo.radius h.geo.bound hx
  have hd := disjoint_disks h.geo.positive h.geo.positive
    (show b+b ≤ ‖n-m‖ by linarith [h.geo.separation])
  have hC : x ∉ tsupport C := fun hc => disjoint_left.mp hd (h.smallB.inside hc) hx'
  rw [Pi.add_apply,image_eq_zero_of_notMem_tsupport hC,add_zero]

theorem centre_inside : χ m ∈ O :=
  h.inside (h.geo.inner rfl ((mem_disk h.geo.positive).mpr (by
    rw [dist_self]; exact h.geo.positive)))

theorem centre_ne_zero : χ m ≠ 0 := by
  rw [map_ne_zero_iff _ (χ).injective]
  exact norm_pos_iff.mp (h.geo.positive.trans h.geo.far)

/-- For small times, the point stays in the moving rigid core. -/
theorem turning_near :
    ∀ᶠ t in 𝓝 (0:ℝ), turning (M+C) t (χ m) = J (χ m - pivot 0 (phase t) (χ m)) := by
  have hc := (χ).symm.continuous.continuousAt.comp (forward_deriv 0 (χ m) 0).continuousAt
  have he : ∀ᶠ t in 𝓝 (0:ℝ), dist ((χ).symm (χ m)) ((χ).symm (pivot 0 (phase t) (χ m))) < R :=
    (continuousAt_const.dist hc).eventually (gt_mem_nhds (by
      simp only [Function.comp_apply,phase_zero,pivot_one,dist_self]
      exact h.geo.radius))
  filter_upwards [he] with t ht
  have hx := (mem_disk h.geo.radius).mpr ht
  rw [pivot_eq,ContinuousLinearEquiv.symm_apply_apply] at hx ⊢
  exact ((pair_core h).rotate h.geo.radius 0 (phase_norm t)).rigid hx

theorem turning_deriv : HasDerivAt (fun t => turning (M+C) t (χ m)) (χ m) 0 := by
  have hd := (forward_deriv 0 (χ m) 0).const_sub (χ m)
  let T := (-(ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hd' := T.hasFDerivAt.comp_hasDerivAt 0 hd
  simp only [phase_zero,pivot_one,map_zero,sub_zero] at hd'
  have hJ : HasDerivAt (fun t => J (χ m - pivot 0 (phase t) (χ m)))
      (-(-(χ m).1), -(-(χ m).2)) 0 := hd'
  rw [neg_neg,neg_neg,Prod.mk.eta] at hJ
  exact hJ.congr_of_eventuallyEq (turning_near h)

theorem return_deriv :
    HasDerivAt (fun t => (A + turning (M+C) t) (χ m)) (χ m) 0 :=
  (turning_deriv h).const_add (A (χ m))

theorem reaction_centre : reaction (M+C) (χ m) = -χ m := by
  have hd := hasDerivAt_timeDerivative (turning (M+C)) (rotate_phase_smooth h.pair.smooth 0) 0 (χ m)
  rw [reaction,Pi.smul_apply,neg_one_smul,hd.unique (turning_deriv h)]

theorem reaction_supported : Supported O (reaction (M+C)) := by
  let F := turning (M+C)
  have hf : ContDiff ℝ ∞ (Function.uncurry F) := rotate_phase_smooth h.pair.smooth 0
  obtain ⟨K,hK,hk,hs⟩ := uniform_support h.pair h.geo.large
  have hi := timeDerivative_tsupport_subset F hf K hK.isClosed hs 0
  have hd (x : Plane) : divergence (timeDerivative F 0) x = 0 := by
    have he : (fun s => divergence (F s) x) = fun _ => 0 :=
      funext fun s => (h.pair.turn h.geo.large (phase_norm s)).sol x
    have hh := FlowAnalysis.LinearizedEulerReconstruction.divergence_hasDerivAt F hf 0 x
    rw [he] at hh
    exact hh.unique (hasDerivAt_const 0 0)
  have H : Supported O (timeDerivative F 0) := ⟨timeDerivative_contDiff F hf 0,
    hK.of_isClosed_subset (isClosed_tsupport _) hi,hi.trans (hk.trans h.inside),hd⟩
  exact H.smul (-1)

/-- The compactly supported field is the solenoidal representative of the
convection, as seen first by taking curl. -/
theorem reaction_curl : planarCurl (reaction (M+C)) = conv (A+M+C) := by
  funext x
  have hd := FlowAnalysis.LinearizedVorticityEvolution.vorticity_hasDerivAt (turning (M+C))
    (rotate_phase_smooth h.pair.smooth 0) 0 x
  have e := hd.unique (dt_deriv (turningCurl_smooth h.pair.smooth 0) 0 x)
  rw [h.rigid.transport h.pair h.geo.large 0 x,turningCurl,phase_zero,rotate_one] at e
  have hz := h.rigid.grad_zero h.inside (Set.eqOn_refl _ _) h.pair.inside x
  have hA : fderiv ℝ (planarCurl A) x (A x) = 0 := congrFun h.first x
  have hV : fderiv ℝ (planarCurl (M+C)) x ((M+C) x) = 0 := congrFun h.steady_pair x
  rw [reaction,curl_smul,Pi.smul_apply,neg_one_smul,e,neg_neg,add_assoc,conv,
    TwoDisk.curl_add h.outer.smooth h.pair.smooth,
    fderiv_add ((planarCurl_contDiff h.outer.smooth).differentiable (by simp) x)
      ((planarCurl_contDiff h.pair.smooth).differentiable (by simp) x),Pi.add_apply]
  simp only [add_apply,map_add,hA,hV,hz,add_zero,zero_add]

end Planar.Dependency
