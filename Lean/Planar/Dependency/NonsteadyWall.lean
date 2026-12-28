module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Dependency.Nonsteady
public import Planar.TwoDisk.Velocity
public import Planar.Linearised.WallQuadraticCurl

/-! # Nonsteadiness of the wall profile for the three-vortex construction -/
@[expose] public noncomputable section
namespace Planar.Dependency
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Shifts Planar.Interior.TwoDisk
open Planar.Linearised.Wall Planar.Linearised.Wall.Quadratic
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
open FlowAnalysis.PhysicalStress (stressDivergence)
open scoped ContDiff
local notation "χ" => Complex.equivRealProdCLM
set_option maxHeartbeats 1200000

variable {Ω Γ O : Set Plane} (dom : Domain Ω Γ)
variable {m n : ℂ} {b R L a : ℝ} {A M C : Plane → Plane}

/-- At every order the orthogonal projection of the stress is the
negative derivative of the return. Its support lies in the original chart. -/
theorem wall_reaction (h : Setup O m n b R L 1 1 A M C) (hi : O ⊆ Ω) (j : ℕ) :
    convection dom j h.whole.smooth = jets dom j (reaction_supported h).smooth := by
  have hk := (reaction_supported h).mono hi
  obtain ⟨Q,_,hv,hcurl⟩ := hk.realize dom
  have hw : ⇑Q.1 =ᵐ[volume.restrict Ω] planarCurl (stressDivergence (tensor (A+M+C))) := by
    rw [reaction_curl h] at hcurl
    filter_upwards [hcurl, ae_restrict_mem dom.isOpen.measurableSet] with x hx ho
    exact hx.trans (tensor_curl dom h.whole.smooth (fun y _ => h.whole.sol y)
      x (subset_closure ho)).symm
  apply realize_injective dom j
  rw [realize_convection,project_smooth dom _ (raw_smooth h.whole.smooth) _
    (jets_ae dom j _) Q.1 hw]
  apply Lp.ext
  filter_upwards [hv,jets_ae dom j hk.smooth] with x h₁ h₂
  change vectorEquiv.symm (curlVelocity dom Q.1 x) = reaction (M+C) x at h₁
  rw [h₂,← h₁]
  ext i
  fin_cases i <;> rfl

theorem wall_nonsteady (h : Setup O m n b R L 1 1 A M C) (hi : O ⊆ Ω) (j : ℕ) :
    convection dom j h.whole.smooth ≠ 0 := by
  rw [wall_reaction dom h hi]
  intro hz
  have hk := reaction_supported h
  have he : reaction (M+C) =ᵐ[volume.restrict Ω] fun _ => 0 := by
    have hh := jets_ae dom j hk.smooth
    rw [hz,map_zero] at hh
    filter_upwards [hh,Lp.coeFn_zero (E := Vec) (p := 2) (μ := volume.restrict Ω)] with x hx hy
    exact (congrArg vectorEquiv.symm (hx.symm.trans hy)).trans (map_zero vectorEquiv.symm)
  have hz' := Measure.eqOn_open_of_ae_eq he dom.isOpen
    hk.smooth.continuous.continuousOn continuousOn_const (hi (centre_inside h))
  rw [reaction_centre h] at hz'
  exact neg_ne_zero.mpr (centre_ne_zero h) hz'

/-- Formula (2.1) centred at zero, with the actual wall Leray projection
and a simultaneous smooth representative in the whole Sobolev scale. -/
theorem raw_nonsteady (ha : 0 < a) (hi : disk 0 (3*a) ⊆ Ω) :
    ∃ (hu : ContDiff ℝ ∞ (Profile.raw a 0)) (k : Plane → Plane) (hk : Supported Ω k),
      (∀ j, convection dom j hu = jets dom j hk.smooth ∧ convection dom j hu ≠ 0) ∧
      k (Profile.c a) = -Profile.c a ∧ -Profile.c a ≠ 0 := by
  rw [raw_sum]
  have h := physical_setup ha
  exact ⟨h.whole.smooth,_,(reaction_supported h).mono hi,
    fun j => ⟨wall_reaction dom h hi j,wall_nonsteady dom h hi j⟩,
    reaction_centre h,neg_ne_zero.mpr (centre_ne_zero h)⟩

end Planar.Dependency
