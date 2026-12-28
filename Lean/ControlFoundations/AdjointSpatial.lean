module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SmoothFamilyLocal
public import FlowAnalysis.PhysicalMeanZeroDensity
public import FlowAnalysis.LinearizedVorticity

/-!
# Localization of convection for projected velocities

The curl of a smooth Leray projection is the curl of the original
field. Polarization of the convection identity leaves two terms
involving these curls. The gradient part vanishes at every order.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.AdjointSpatial

open Set FlowAnalysis RealSmoothSobolev PhysicalMean PhysicalMeanZeroDensity
open CoreTransportSobolev PhysicalQuadratic PhysicalControlMomentum TorusSobolev
open PeriodicStationarity GlobalVectorCalculus GlobalBackgroundForces
open LinearizedVorticity LocalTorusForcing TorusFourier

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ
variable {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))} {ω : Set Torus}

def support (u : SmoothField) : Set Torus :=
  tsupport (quotient u (smooth u) (periodic u))

theorem support_closed (u : SmoothField) : IsClosed (support u) := isClosed_tsupport _

theorem support_lift (u : SmoothField) :
    tsupport (u : Plane → Plane) ⊆ toTorus ⁻¹' support u := by
  apply closure_minimal _ ((support_closed u).preimage toTorus_continuous)
  intro p hp
  exact subset_tsupport (quotient u (smooth u) (periodic u)) hp

theorem support_descend (u : SmoothField) {S : Set Torus} (hS : IsClosed S)
    (hs : tsupport (u : Plane → Plane) ⊆ toTorus ⁻¹' S) : support u ⊆ S := by
  apply closure_minimal _ hS
  intro q hq
  obtain ⟨p,rfl⟩ := toTorus_surjective q
  exact hs (subset_tsupport (u : Plane → Plane) hq)

theorem support_sub (u v : SmoothField) : support (u-v) ⊆ support u ∪ support v := by
  apply support_descend _ ((support_closed u).union (support_closed v))
  exact (tsupport_sub (u : Plane → Plane) (v : Plane → Plane)).trans
    (union_subset_union (support_lift u) (support_lift v))

def spin (u v : SmoothField) : SmoothField :=
  ⟨fun p => planarCurl u p • quarterTurn ((v : Plane → Plane) p),
    (planarCurl_contDiff (smooth u)).smul (quarterTurn_contDiff (smooth v)),
    fun p n => by simp only [planarCurl_periodic (periodic u),periodic v]⟩

theorem spin_support (u v : SmoothField) {S : Set Torus} (hS : IsClosed S)
    (hc : tsupport (planarCurl u) ⊆ toTorus ⁻¹' S) : support (spin u v) ⊆ S :=
  support_descend _ hS ((tsupport_smul_subset_left (planarCurl u)
    (fun p => quarterTurn ((v : Plane → Plane) p))).trans hc)

theorem support_spin (u v : SmoothField) : support (spin u v) ⊆ support u :=
  spin_support u v (support_closed u) ((planarCurl_tsupport_subset u).trans (support_lift u))

theorem spin_leray (u v : SmoothField) : spin (lerayField u) v = spin u v := by
  apply Subtype.ext
  funext p
  change planarCurl (SmoothHelmholtz.smoothLerayPhysical _ (smooth u) (periodic u)) p •
    quarterTurn ((v : Plane → Plane) p) = planarCurl u p • _
  rw [planarCurl_smoothLerayPhysical]

theorem spin_sub (u v w : SmoothField) : spin (u-v) w = spin u w - spin v w := by
  have ha : spin ((u-v)+v) w = spin (u-v) w + spin v w := by
    apply Subtype.ext
    funext p
    change planarCurl (fun q => ((u-v : SmoothField) : Plane → Plane) q + (v : Plane → Plane) q) p •
      quarterTurn ((w : Plane → Plane) p) = _
    rw [planarCurl_add (smooth (u-v)) (smooth v),add_smul]
    rfl
  rw [sub_add_cancel] at ha
  exact eq_sub_of_add_eq ha.symm

theorem spin_project_self (m : ℕ) (Y : SmoothField) :
    projection (m:ℝ) (realize m (spin Y Y)) = selfConvection m Y (smooth Y) (periodic Y) :=
  projection_vorticityForce m Y (smooth Y) (periodic Y)

theorem self_mean (Y : SmoothField) (hY : Y ∈ PhysicalPhaseSpace.solenoidalFields) :
    physicalMean (spin Y Y) = 0 := by
  apply (momentum_realize_zero_iff 0 _).mp
  rw [← momentum_projection,spin_project_self]
  exact momentum_selfConvection 0 Y hY

/-- The full self-convection of the projected velocity comes from a
localized, zero-mean forcing supported inside the original source. -/
theorem self_mem (hA : SmoothFamily.LocalForcingAvailable m A ω) (h : SmoothField)
    (hs : tsupport (quotient h (smooth h) (periodic h)) ⊆ ω) :
    selfConvection m (lerayField h) (smooth _) (periodic _) ∈ A := by
  rw [← spin_project_self]
  apply hA _ _ (self_mean _ (lerayField_divergence h))
  rw [spin_leray]
  exact (support_spin _ _).trans hs

def crossGradient (u v : SmoothField) : SmoothField :=
  ⟨planarGradient (crossEnergy u v),
    planarGradient_contDiff (crossEnergy_contDiff (smooth u) (smooth v)),
    planarGradient_periodic (crossEnergy_periodic (periodic u) (periodic v))⟩

theorem project_crossGradient (m : ℕ) (u v : SmoothField) :
    projection (m:ℝ) (realize m (crossGradient u v)) = 0 :=
  projection_planarGradient m (crossEnergy u v) (crossEnergy_contDiff (smooth u) (smooth v))
    (crossEnergy_periodic (periodic u) (periodic v))

theorem spin_project_mixed (m : ℕ) (Y v : SmoothField) :
    projectedMixed m Y v (smooth _) (smooth _) (periodic _) (periodic _) =
      projection (m:ℝ) (realize m (spin Y v + spin v Y)) := by
  let M : SmoothField := ⟨physicalMixed Y v,physicalMixed_contDiff (smooth Y) (smooth v),
    physicalMixed_periodic (periodic Y) (periodic v)⟩
  have hM : M = crossGradient Y v + spin Y v + spin v Y := by
    apply Subtype.ext
    funext p
    exact physicalMixed_eq_gradient_curl ((smooth Y).differentiable (by simp) p)
      ((smooth v).differentiable (by simp) p)
  change projection (m:ℝ) (realize m M) = _
  simp only [hM,map_add,project_crossGradient,zero_add]

end ControlFoundations.AdjointSpatial
