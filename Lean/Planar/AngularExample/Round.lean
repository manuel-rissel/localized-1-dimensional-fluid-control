module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.AngularExample.Split

/-! # Steady vortices with prescribed closed supports -/

@[expose] public noncomputable section
namespace Planar.Interior.AngularExample
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage Shifts TwoDisk
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
open Profile (atCentre angular coreCut)
open ControlFoundations.RadialCutoffs (χ_one χ_zero)
open WallEvolution
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm
local notation "μ" => volume.restrict Ω
variable {a b B R r σ : ℝ} {o x y z : Plane} {O : Set Plane}
  {g : ℝ → ℝ} {u v : Plane → Plane}

/-- Closed Euclidean disk in the physical coordinates of the chart. -/
def closed (z : Plane) (r : ℝ) : Set Plane := {x | Profile.sq (x-z) ≤ r^2}

theorem closed_ball (z : Plane) (hr : 0 < r) :
    closed z r = χ '' Metric.closedBall (ℭ z) r := by
  ext x
  rw [closed,mem_ofPred,sq_dist, sq_le_sq₀ dist_nonneg hr.le]
  exact ⟨fun h => ⟨ℭ x,h,(χ).apply_symm_apply _⟩,by
    rintro ⟨p,h,rfl⟩
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact h⟩

theorem compact_closed (z : Plane) (hr : 0 < r) : IsCompact (closed z r) := by
  rw [closed_ball z hr]
  exact (isCompact_closedBall _ _).image (χ).continuous

theorem closed_inside (z : Plane) (hr : 0 < r) (hb : r < B) : closed z r ⊆ disk z B := by
  intro x hx
  exact lt_of_le_of_lt (show Profile.sq (x-z) ≤ r^2 from hx) (by nlinarith : r^2 < B^2)

theorem circular_support (z : Plane) (h : ∀ t, r^2 ≤ t → g t = 0) :
    tsupport (atCentre g z) ⊆ closed z r := by
  apply closure_minimal _ (isClosed_le (Seed.sq_smooth.continuous.comp
    (continuous_id.sub (continuous_const (y := z)))) (continuous_const (y := r^2)))
  intro x hx
  apply le_of_not_gt
  intro h'
  apply hx
  change r^2 < Profile.sq (x-z) at h'
  simp [atCentre,Profile.spin,← sub_eq_add_neg,h _ h'.le]

theorem circular (hg : ContDiff ℝ ∞ g) (hr : 0 < r) (h : ∀ t, r^2 ≤ t → g t = 0)
    (hi : closed z r ⊆ O) : Supported O (atCentre g z) :=
  ⟨Profile.smooth_at hg _,(compact_closed z hr).of_isClosed_subset (isClosed_tsupport _)
    (circular_support z h),(circular_support z h).trans hi,Profile.div_at hg _⟩

theorem core_off (b : ℝ) (hB : 0 < B) (t : ℝ) (ht : B^2 ≤ t) :
    coreCut b B t = 0 := by
  apply χ_zero
  simpa only [Real.sqrt_sq hB.le] using Real.sqrt_le_sqrt ht

theorem spin_is_core (hb : 0 < b) (hB : b < B) (q : ℂ) :
    Core (atCentre (coreCut b B) (χ q)) q b 1 := by
  intro x hx
  have hc : coreCut b B (Profile.sq (x-χ q)) = 1 :=
    χ_one hB (Real.sqrt_le_iff.mpr ⟨hb.le,(show Profile.sq (x-χ q) < b^2 from hx).le⟩)
  simp only [atCentre,Profile.spin,← sub_eq_add_neg,hc,one_smul,J,neg_mul,one_mul]

theorem core_steady (hb : 0 < b) (hB : b < B) (z : Plane) :
    Steady (atCentre (coreCut b B) z) := by
  have he : atCentre (coreCut b B) z = Extension.field (move (coreStream b B) z) := by
    funext x
    rw [translated_field (core_smooth hb hB),core_field hb hB]
    rfl
  rw [he]
  unfold Steady conv
  rw [field_curl]
  exact steady_move (core_smooth hb hB) (core_circular hb hB).steady

theorem seed_steady (σ : ℝ) (z : Plane) : Steady (atCentre (seedCoefficient σ) z) := by
  have he : atCentre (seedCoefficient σ) z = Extension.field (move (Seed.stream σ) z) := by
    funext x
    rw [translated_field (Seed.stream_smooth _),Seed.stream_field]
    rfl
  rw [he]
  unfold Steady conv
  rw [field_curl]
  exact steady_move (Seed.stream_smooth _) (Seed.self_zero _)

end Planar.Interior.AngularExample
