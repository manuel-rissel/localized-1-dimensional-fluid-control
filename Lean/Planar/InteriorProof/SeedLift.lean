module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.SeedDisks
public import Planar.InteriorProof.WallLaplacian
public import Planar.InteriorProof.PropPunctured
public import Planar.InteriorProof.Admissible

/-! # Dirichlet reconstruction of the shifted compact stream and its differences -/

@[expose] public noncomputable section
namespace Planar.Interior.Shifts
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
variable {Ω Γ : Set Plane}

/-- Reconstruction on the physical domain. The square-integrability
condition holds for every smooth compactly supported stream. -/
def vortex (dom : Domain Ω Γ) (k : Plane → ℝ) (z : Plane) : X Ω := by
  classical
  exact if h : MemLp (planarLap (move k z)) 2 (volume.restrict Ω) then
    reconstruction dom.curl_bijective (h.toLp _) else 0

theorem vortex_curl (dom : Domain Ω Γ) {k : Plane → ℝ} (z : Plane)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) :
    ⇑(curl Ω (vortex dom k z)) =ᵐ[volume.restrict Ω] planarLap (move k z) := by
  have h : MemLp (planarLap (move k z)) 2 (volume.restrict Ω) :=
    (planarLap_smooth (move_smooth hk z)).continuous.memLp_of_hasCompactSupport
      ((move_compact hc z).of_isClosed_subset (isClosed_tsupport _) (planarLap_support _))
  rw [vortex,dite_eq_left h,curl_reconstruction]
  exact h.coeFn_toLp

private theorem field_of_lap (dom : Domain Ω Γ) {q : Plane → ℝ} {y : X Ω}
    (hq : ContDiff ℝ ∞ q) (hs : tsupport q ⊆ Ω)
    (he : ⇑(curl Ω y) =ᵐ[volume.restrict Ω] planarLap q) :
    ⇑(val Ω y) =ᵐ[volume.restrict Ω] vectorEquiv ∘ Extension.field q := by
  have hw (x : Plane) (hx : x ∈ frontier Ω) : q x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx.2 (dom.isOpen.interior_eq.symm ▸ hs h))
  have hv := laplace_reconstruction dom hq hw he
  rw [reconstruction_curl] at hv
  refine hv.trans (Eventually.of_forall fun x => ?_)
  apply vectorEquiv.symm.injective
  rw [Function.comp_apply,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply]
  simp [vectorEquiv_symm_apply,Extension.field]

theorem vortex_ae (dom : Domain Ω Γ) {k : Plane → ℝ} {z : Plane}
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (hs : tsupport (move k z) ⊆ Ω) :
    ⇑(val Ω (vortex dom k z)) =ᵐ[volume.restrict Ω] vectorEquiv ∘ Extension.field (move k z) :=
  field_of_lap dom (move_smooth hk z) hs (vortex_curl dom z hk hc)

theorem lap_eq (q : Plane → ℝ) (hq : ContDiff ℝ ∞ q) :
    planarLap q = Moments.lap q := by
  rw [← coordinate_eq_planarLap]
  funext x
  exact FlowAnalysis.PlanarHarmonic.coordinateLaplacian_eq_directional q x
    (hq.of_le (by simp) |>.contDiffAt)

private theorem integral_move_sub {k : Plane → ℝ} (hk : ContDiff ℝ ∞ k)
    (hc : HasCompactSupport k) (u p : Plane) :
    (∫ x, (move k u - move k p) x) = 0 := by
  have hi (a : Plane) : Integrable (move k a) :=
    (move_smooth hk a).continuous.integrable_of_hasCompactSupport (move_compact hc a)
  simp only [Pi.sub_apply]
  rw [integral_sub (hi u) (hi p)]
  simp only [move,integral_sub_right_eq_self,sub_self]

/-- The radial moment of a difference vanishes by translation invariance
of the stream integral. All four moment conditions thus hold even when
neither summand individually satisfies the radial condition. -/
theorem difference_test (dom : Domain Ω Γ) {k : Plane → ℝ} {u p : Plane}
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (hu : tsupport (move k u) ⊆ Ω) (hp : tsupport (move k p) ⊆ Ω) :
    ∃ w : tests dom Ω, w.val = vortex dom k u - vortex dom k p ∧
      EqOn (Tests.field w) (Extension.field (move k u - move k p)) Ω ∧
      EqOn (Tests.ζ w) (Moments.lap (move k u - move k p)) Ω := by
  let q := move k u - move k p
  let y := vortex dom k u - vortex dom k p
  have hq : ContDiff ℝ ∞ q := (move_smooth hk u).sub (move_smooth hk p)
  have hqc : HasCompactSupport q := (move_compact hc u).sub (move_compact hc p)
  have hqs : tsupport q ⊆ Ω := (tsupport_sub _ _).trans (union_subset hu hp)
  have he : ⇑(curl Ω y) =ᵐ[volume.restrict Ω] planarLap q := by
    rw [show curl Ω y = curl Ω (vortex dom k u) - curl Ω (vortex dom k p) from map_sub _ _ _]
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [vortex_curl dom u hk hc,vortex_curl dom p hk hc] with x h₁ h₂
    rw [Pi.sub_apply,h₁,h₂]
    exact (lap_difference (move_smooth hk u) (move_smooth hk p) x).symm
  have hs := (planarLap_support q).trans hqs
  have hr : Represents (curl Ω y) (planarLap q) :=
    ⟨planarLap_smooth hq,hqc.of_isClosed_subset (isClosed_tsupport _) (planarLap_support q),
      hs,he.symm⟩
  have hy : y ∈ tests dom Ω := by
    refine (tests_iff dom y).mpr ⟨⟨_,hr,hs⟩,(moments_iff dom y).mpr ?_⟩
    intro a
    have hi : (∫ x, q x) = 0 := integral_move_sub hk hc u p
    calc
      pairing a y = ∫ x in Ω, a.eval x * planarLap q x := by
        apply integral_congr_ae
        filter_upwards [he] with x hx
        rw [hx]
      _ = 0 := by rw [four_lap_on_domain a hq hqc hqs,hi,mul_zero]
  let w : tests dom Ω := ⟨y,hy⟩
  refine ⟨w,rfl,?_,?_⟩
  · have hv := (Tests.velocity_ae w).symm.trans (field_of_lap dom hq hqs he)
    have h := Measure.eqOn_open_of_ae_eq hv dom.isOpen
      (Tests.velocity_smooth w).continuous.continuousOn
      (vectorEquiv.continuous.comp (Extension.field_smooth hq).continuous).continuousOn
    intro x hx
    rw [Tests.field_eq,h hx,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply]
  · intro x _
    exact congrFun (((Tests.represents w).unique hr).trans (lap_eq q hq)) x

end Planar.Interior.Shifts
