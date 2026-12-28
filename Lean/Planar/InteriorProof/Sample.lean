module

public import Planar.InteriorProof.JointData

/-! # From classical functions to Euler-time motion data -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

local notation "μ" => volume.restrict Ω
variable {g : ℝ → Plane → ℝ} {p : Plane → ℝ} (dom : Domain Ω Γ)

include dom in
theorem scalar_memLp (hp : Continuous p) : MemLp p 2 μ :=
  (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mpr
    (((hp.norm.pow 2).continuousOn.integrableOn_compact
      dom.bounded.isCompact_closure).mono_set subset_closure)

def value (hp : Continuous p) : Scalar Ω := (scalar_memLp dom hp).toLp p

theorem value_ae (hp : Continuous p) : ⇑(value dom hp) =ᵐ[μ] p :=
  (scalar_memLp dom hp).coeFn_toLp

include dom in
theorem compact_of_inside (hs : tsupport p ⊆ Ω) : HasCompactSupport p :=
  dom.bounded.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) (hs.trans subset_closure)

def test (hp : ContDiff ℝ ∞ p) (hs : tsupport p ⊆ Ω) : TestSpace Ω :=
  ⟨value dom hp.continuous, p, hp, compact_of_inside dom hs, hs,(value_ae dom hp.continuous).symm⟩

theorem test_rep (hp : ContDiff ℝ ∞ p) (hs : tsupport p ⊆ Ω) :
    representative Ω (test dom hp hs) = p :=
  (representative_represents _).unique
    ⟨hp,compact_of_inside dom hs,hs,(value_ae dom hp.continuous).symm⟩

/-- Package a jointly smooth function with interior support on each slice.
No fixed compact support is needed uniformly in all real times. -/
def sample (hg : ContDiff ℝ ∞ (Function.uncurry g)) (hs : ∀ t, tsupport (g t) ⊆ Ω) :
    Motion Ω where
  q t := pack dom (test dom (smooth_slice hg t) (hs t))
  r t := value dom (smooth_slice (smooth_dt hg) t).continuous
  cont := pack_continuous dom hg (fun t => test_rep dom (smooth_slice hg t) (hs t))
  slope := L2_continuous dom (smooth_dt hg).continuous (fun t => value_ae dom (smooth_slice (smooth_dt hg) t).continuous)
  deriv t := L2_deriv dom (smooth_dt hg).continuous (dt_deriv hg)
    (fun u => value_ae dom (smooth_slice hg u).continuous)
    (value_ae dom (smooth_slice (smooth_dt hg) t).continuous)

theorem sample_valid (hg : ContDiff ℝ ∞ (Function.uncurry g)) (hs : ∀ t, tsupport (g t) ⊆ Ω)
    (t : ℝ) : (sample dom hg hs).q t ∈ valid dom := pack_valid dom _

theorem sample_ae (hg : ContDiff ℝ ∞ (Function.uncurry g)) (hs : ∀ t, tsupport (g t) ⊆ Ω)
    (t : ℝ) : ⇑((sample dom hg hs).q t).1 =ᵐ[μ] g t := value_ae dom (smooth_slice hg t).continuous

theorem sample_dt (hg : ContDiff ℝ ∞ (Function.uncurry g)) (hs : ∀ t, tsupport (g t) ⊆ Ω)
    (t : ℝ) : ⇑((sample dom hg hs).r t) =ᵐ[μ] dt g t := value_ae dom (smooth_slice (smooth_dt hg) t).continuous

def Velocity (dom : Domain Ω Γ) (Q : Data Ω) (v : Plane → Plane) : Prop :=
  (fun x => vectorEquiv.symm (val Ω (reconstruction dom.curl_bijective Q.1) x)) =ᵐ[μ] v

theorem sample_advection (hg : ContDiff ℝ ∞ (Function.uncurry g)) (hs : ∀ t, tsupport (g t) ⊆ Ω)
    {Q : Data Ω} {v : Plane → Plane} (hQ : Velocity dom Q v) (t : ℝ) :
    ⇑(((sample dom hg hs).q t).2.2.1 Q.1) =ᵐ[μ] fun x => fderiv ℝ (g t) x (v x) := by
  have h := coupling_ae dom (test dom (smooth_slice hg t) (hs t)) Q.1
  rw [test_rep] at h
  refine h.trans ?_
  filter_upwards [hQ] with x hx
  exact congrArg (fderiv ℝ (g t) x) hx

theorem split_derivative (hg : ContDiff ℝ ∞ (Function.uncurry g)) (t : ℝ) (x v : Plane) :
    fderiv ℝ (Function.uncurry g) (t,x) (1,v) = dt g t x + fderiv ℝ (g t) x v := by
  have hd := (hg.differentiable (by simp) (t,x)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  have he : fderiv ℝ (g t) x v = fderiv ℝ (Function.uncurry g) (t,x) (0,v) := by
    rw [show fderiv ℝ (g t) x = _ from hd.fderiv]
    rfl
  rw [he,dt,← map_add]
  simp

end Planar.Interior.Passage
