module
public import SingleControl.ConeTraceGraph
public import SingleControl.ConeWall

/-! # From L² arclength data to the dual input in the variational equation -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {u : Plane → Vec} {Y : Plane → Plane}
  {j : H1 Ω} {M : ℝ}
open Planar.ArcControl
variable {c : Arcs Ω Γ} {T : ℝ}

abbrev BoundaryData (c : Arcs Ω Γ) := Lp ℝ 2 (Inlet.ds c)
abbrev Signals (c : Arcs Ω Γ) (T : ℝ) := Lp (BoundaryData c) 2 (time T)

def traceMap (h : Domain Ω Γ) (c : Arcs Ω Γ) := (tangent_trace h c).choose

def insertion (h : Domain Ω Γ) (c : Arcs Ω Γ) : BoundaryData c →L[ℝ] H1 Ω :=
  (traceMap h c).adjoint

theorem insertion_eq (h : Domain Ω Γ) (a : BoundaryData c) (j : H1 Ω) :
    dualInput Ω (insertion h c a) j = ⟪a,traceMap h c j⟫_ℝ :=
  (traceMap h c).adjoint_inner_left j a

theorem smooth_pairing (h : Domain Ω Γ) (a : BoundaryData c)
    (hu : ContDiff ℝ ∞ u) (he : ⇑(j.val 0) =ᵐ[volume.restrict Ω] u) :
    dualInput Ω (insertion h c a) j =
      ∫ y in Planar.ArcControl.region c, a y * tau c u y := by
  rw [insertion_eq,L2.inner_def]
  have he' : ⇑(traceMap h c j) =ᵐ[Inlet.ds c] tau c u :=
    (tangent_trace h c).choose_spec j u hu he
  apply integral_congr_ae
  filter_upwards [he'] with y hy
  rw [hy]
  exact real_inner_comm _ _

theorem tau_zero (h : Domain Ω Γ) (hu : ZeroTau Ω u) {y : ℝ}
    (hy : y ∈ Planar.ArcControl.region c) : tau c u y = 0 := by
  have hi := union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self hy
  obtain ⟨ρ,hρ,h₀,hn,hr,hc⟩ := c.normal y hi
  rw [tau,hc,map_smul,inner_smul_right,hu _ (c.frontier_mem h hi) ρ hρ h₀ hn hr,mul_zero]

theorem insertion_wall (h : Domain Ω Γ) (a : BoundaryData c) :
    dualInput Ω (insertion h c a) ∈ Wall Ω := by
  intro j u hu he hz
  rw [smooth_pairing h a hu he]
  exact setIntegral_eq_zero_of_forall_eq_zero fun y hy =>
    mul_eq_zero_of_right _ (tau_zero h hz hy)

/-- Riesz coordinates of an L² arclength input. -/
def wallSignal (h : Domain Ω Γ) (c : Arcs Ω Γ) (T : ℝ) :
    Signals c T →L[ℝ] Lp (H1 Ω) 2 (time T) :=
  lift T (insertion h c)

theorem wallSignal_ae (h : Domain Ω Γ) (g : Signals c T) :
    ⇑(wallSignal h c T g) =ᵐ[time T] fun r => insertion h c (g r) :=
  lift_ae (insertion h c) g

theorem wallSignal_trace (h : Domain Ω Γ) (g : Signals c T) :
    TraceInput Ω T (wallSignal h c T g) := by
  filter_upwards [wallSignal_ae h g] with r hr
  rw [hr]
  exact insertion_wall h _
end SingleControl.Cone.Rough
