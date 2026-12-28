module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Dependency.Profile
public import Planar.Centres

/-!
# The two closed disks for the three-vortex construction

The same half-plane works for the physical cutoff radius and the larger
open disk used to enclose the topological support. Both rotation speeds
are one on the prescribed cores.
-/
@[expose] public noncomputable section
namespace Planar.Dependency
open Set Metric LocalizedBoundary.Spatial
open ControlFoundations.RadialCutoffs (χ_one)
set_option maxHeartbeats 950000
variable {a b : ℝ}

/-- The closed disks have equal orbital radii, centre distance a, and
a common open half-disk. The separating form is projection onto the
first coordinate. This proves the geometric conditions at b = a/10
and, at the same time, for any b up to a/8. -/
theorem three_vortex_geometry (ha : 0 < a) (hb : a/10 ≤ b) (hb' : b ≤ a/8) :
    0 < a/20 ∧ a/20 ≤ b ∧ a/1000 < a/20/8 ∧
    ‖Centres.p a‖ = ‖(a : ℂ)‖ ∧ ‖Centres.p a - a‖ = a ∧
    Disjoint (closedBall (Centres.p a) b) (closedBall (a : ℂ) b) ∧
    ∃ l : ℂ →ₗ[ℝ] ℝ, ∀ x ∈ closedBall (a : ℂ) b ∪ closedBall (Centres.p a) b,
      ‖x‖ < 2*a ∧ 0 < l x := by
  have hm : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  refine ⟨by positivity,by linarith,by linarith,(Centres.radius ha).trans hm.symm,
    Centres.distance ha,?_,Complex.reCLM.toLinearMap,?_⟩
  · apply Set.disjoint_left.mpr
    intro x hx hy
    rw [mem_closedBall,dist_eq_norm] at hx hy
    have h := norm_sub_le (Centres.p a - x) ((a : ℂ) - x)
    rw [sub_sub_sub_cancel_right,Centres.distance ha,norm_sub_rev _ x,norm_sub_rev _ x] at h
    linarith
  intro x hx
  have aux (c : ℂ) (h : x ∈ closedBall c b) (hr : ‖c‖ = a) (hc : a/2 ≤ c.re) :
      ‖x‖ < 2*a ∧ 0 < x.re := by
    rw [mem_closedBall,dist_eq_norm] at h
    have hh := Complex.re_le_norm (c-x)
    rw [Complex.sub_re,norm_sub_rev] at hh
    exact ⟨by linarith [norm_le_norm_sub_add x c],by linarith⟩
  rcases hx with h | h
  · exact aux _ h hm (by rw [Complex.ofReal_re]; linarith)
  · exact aux _ h (Centres.radius ha) le_rfl

/-- Both rotation hypotheses for the actual fields in (2.1). -/
theorem rotation_cores (ha : 0 < a) :
    (∀ x : Plane, Profile.sq x < (2*a)^2 → outer a x = (-x.2,x.1)) ∧
    (∀ x : Plane, Profile.sq (x-Profile.c a) < (a/20)^2 →
      middle a x = (-(x-Profile.c a).2,(x-Profile.c a).1)) := by
  have core {r R : ℝ} (hr : 0 < r) (hR : r < R) (x : Plane) (hx : Profile.sq x < r^2) :
      Profile.spin (Profile.coreCut r R) x = (-x.2,x.1) := by
    have h : Profile.coreCut r R (Profile.sq x) = 1 :=
      χ_one hR (Real.sqrt_le_iff.mpr ⟨hr.le,hx.le⟩)
    simp [Profile.spin,h]
  constructor
  · intro x hx
    simpa only [outer,Profile.atCentre,neg_zero,add_zero] using
      core (by positivity : 0 < 2*a) (by linarith : 2*a < 5*a/2) x hx
  · intro x hx
    simpa only [middle,Profile.atCentre,← sub_eq_add_neg] using
      core (by positivity : 0 < a/20) (by linarith : a/20 < a/10) (x-Profile.c a) hx

end Planar.Dependency
