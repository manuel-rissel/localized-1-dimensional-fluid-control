module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.RotationCores

/-!
# Linearized Euler equations for the two composite paths

The first path rotates the two constituents simultaneously. For
the second path the background vanishes near the fixed medium vortex
and the center of the small vortex describes a circle.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.RotationEquations

open Set Filter FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalStress Periodization PeriodicVortices LargePeriodicStationarity
open CoreTransportSobolev PhysicalQuadratic PhysicalTranslatedInteractions
open TranslatedInteractions Profiles RigidCore RotationPlane LocalCoreTransport
open RotationCores RigidEvolution MixedLinearity
open scoped Topology

abbrev Plane := ℝ × ℝ

def mixed (m : ℕ) (Y W : SmoothField) : Sobolev (m : ℝ) :=
  projectedMixed m Y W (smooth _) (smooth _) (periodic _) (periodic _)

def Solves (Y : SmoothField) (W : ℝ → SmoothField) : Prop :=
  ∀ (m : ℕ) (t : ℝ), HasDerivAt (fun r => realize m (W r)) (-mixed m Y (W t)) t

theorem mixed_add (m : ℕ) (Y V W : SmoothField) :
    mixed m Y (V+W) = mixed m Y V + mixed m Y W :=
  projectedMixed_add_right m Y V W (smooth _) (smooth _) (smooth _)
    (periodic _) (periodic _) (periodic _)

theorem mixed_sub (m : ℕ) (Y V W : SmoothField) :
    mixed m Y (V-W) = mixed m Y V - mixed m Y W :=
  HydrodynamicError.projectedMixed_sub_right m Y V W (smooth _) (smooth _) (smooth _)
    (periodic _) (periodic _) (periodic _)

theorem Solves.add {Y : SmoothField} {V W : ℝ → SmoothField}
    (hV : Solves Y V) (hW : Solves Y W) : Solves Y (fun t => V t + W t) := by
  intro m t
  simp only [map_add, mixed_add,neg_add]
  exact (hV m t).add (hW m t)

theorem Solves.sub {Y : SmoothField} {V W : ℝ → SmoothField}
    (hV : Solves Y V) (hW : Solves Y W) : Solves Y (fun t => V t - W t) := by
  intro m t
  simp only [map_sub, mixed_sub]
  rw [show -(mixed m Y (V t) - mixed m Y (W t)) =
    -mixed m Y (V t) - -mixed m Y (W t) by abel]
  exact (hV m t).sub (hW m t)

theorem fixed_medium {s : ℝ} (hs : 0 < s) (Y : SmoothField) (κ : ℝ) (c : Plane)
    (hvan : ∀ x ∈ tsupport (RadialCutoffs.largeV false s c.1 c.2), (Y : Plane → Plane) =ᶠ[𝓝 x] fun _ => 0) :
    Solves (κ • Y) (fun _ => large hs c) := by
  intro m t
  have hmix : physicalMixed Y (large hs c) = fun _ => 0 := by
    funext p
    have h := mixedTransport_periodic_of_planar_core zero_lt_one
      (RadialCutoffs.largeV_hasCompactSupport false hs c.1 c.2) (RadialCutoffs.largeV_contDiff false hs c.1 c.2)
      ((smooth Y).differentiable (by simp)) (periodic _) hvan p
    rw [map_zero] at h
    exact h
  have hz : mixed m Y (large hs c) = 0 := by
    unfold mixed projectedMixed
    rw [planarSobolev_congr m _ (fun _ => 0) _ contDiff_const _ (fun _ _ => rfl) hmix]
    change TorusSobolev.projection (m : ℝ) (realize m 0) = 0
    rw [(realize m).map_zero,map_zero]
  have hsmul : mixed m (κ • Y) (large hs c) = κ • mixed m Y (large hs c) :=
    projectedMixed_smul_left m Y (large hs c) (smooth _) (smooth _)
      (periodic _) (periodic _) κ
  rw [hsmul,hz,smul_zero,neg_zero]
  exact hasDerivAt_const _ _

theorem outer_medium {a : ℝ} (ha : 0 < a) (hsmall : a < 1/10)
    (c : Plane) (hc : ‖E c‖ = a) (κ : ℝ) :
    Solves (κ • outerField (show 0 < a/2 by positivity) 0)
      (fun t => large (show 0 < a/50 by positivity) (orbit 0 c κ t)) := by
  intro m t
  apply large_linearized_euler_scaled m (show 0 < a/50 by positivity)
    (outerField (show 0 < a/2 by positivity) 0) (smooth _) (periodic _)
    κ 0 (orbit 0 c κ) (orbit_smooth _ _ _) (orbit_derivative _ _ _ _)
  intro p hp
  have h := large_E_support (show 0 < a/50 by positivity) _ _ hp
  have ho := orbit_radius 0 c κ t
  apply outerField_germ _ (by linarith)
  linarith [triangle p (orbit 0 c κ t) 0, show ‖E (c-0)‖ = a by rwa [sub_zero]]

theorem outer_seed {a : ℝ} (ha : 0 < a) (hsmall : a < 1/10)
    (d : Plane) (hd : ‖E d‖ = a) (κ : ℝ) :
    Solves (κ • outerField (show 0 < a/2 by positivity) 0)
      (fun t => centeredField (show 0 < a/1000 by positivity) (orbit 0 d κ t)) := by
  intro m t
  apply centered_linearized_euler_scaled m (show 0 < a/1000 by positivity)
    (outerField (show 0 < a/2 by positivity) 0) (smooth _) (periodic _)
    κ 0 (orbit 0 d κ) (orbit_smooth _ _ _) (orbit_derivative _ _ _ _)
  intro p hp
  have h := seed_E_support (show 0 < a/1000 by positivity) _ _ hp
  have ho := orbit_radius 0 d κ t
  apply outerField_germ _ (by linarith)
  linarith [triangle p (orbit 0 d κ t) 0, show ‖E (d-0)‖ = a by rwa [sub_zero]]

abbrev moving {a : ℝ} (ha : 0 < a) (c d : Plane) :=
  composite (show 0 < a/50 by positivity) (show 0 < a/1000 by positivity) c d

/-- Both centers rotate around the origin with the same signed velocity. -/
theorem outer {a : ℝ} (ha : 0 < a) (hsmall : a < 1/10)
    (c d : Plane) (hc : ‖E c‖ = a) (hd : ‖E d‖ = a) (κ : ℝ) :
    Solves (κ • outerField (show 0 < a/2 by positivity) 0)
      (fun t => moving ha (orbit 0 c κ t) (orbit 0 d κ t)) := by
  exact (outer_medium ha hsmall c hc κ).add (outer_seed ha hsmall d hd κ)

/-- Only the small vortex moves. The separation conditions concern the
fixed geometry of the chosen background, and the orbit condition holds
throughout the rotation, not just at its endpoints. -/
theorem inner {a : ℝ} (ha : 0 < a) (hsmall : a < 1/10)
    (q b c z d : Plane) (κ : ℝ)
    (hq : ‖E q‖ = a) (hb : ‖E b‖ = a) (hc : ‖E c‖ = a)
    (hqb : a/3 < ‖E (q-b)‖)
    (hsep : ∀ x ∈ ({c, -c} : Set Plane), a/3 < ‖E (x-q)‖ ∧
      a/3 < ‖E (x-(-q))‖ ∧ a/3 < ‖E (x-b)‖)
    (hqd : ‖E (q-d)‖ < a/50)
    (hzd : ∀ s, ‖E (orbit q z κ s-d)‖ < a/50) :
    Solves (κ • moving ha q b) (fun t => moving ha c (orbit q z κ t)) := by
  have h₀ := fixed_medium (show 0 < a/50 by positivity) (moving ha q b) κ c
    (composite_vanish ha hsmall q b c hq hb hc (hsep c (by simp)))
  apply h₀.add (W := fun t =>
    centeredField (show 0 < a/1000 by positivity) (orbit q z κ t))
  intro m t
  exact centered_linearized_euler_scaled m (show 0 < a/1000 by positivity)
    (moving ha q b) (smooth _) (periodic _) κ q (orbit q z κ)
    (orbit_smooth _ _ _) (orbit_derivative _ _ _ _)
    (composite_rigid ha hsmall q b (orbit q z κ t) d hq hb hqb hqd (hzd t))

end ControlFoundations.RotationEquations
