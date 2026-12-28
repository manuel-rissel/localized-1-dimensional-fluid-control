module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PeriodicCutoffs

public import ControlFoundations.RigidCore
public import FlowAnalysis.CoreProfileExpansion
public import FlowAnalysis.GlobalBackgroundForces

/-!
# Periodic rigid-core interactions

Compact periodization preserves both transport terms. The periodic scalar
potential removes precisely the extra gradient from rigid rotation under
the genuine Leray projector.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.RigidPeriodic

open Set Filter FlowAnalysis
open PhysicalStress Periodization PeriodicStationarity PeriodicVortices GlobalVectorCalculus
open CoreTransportSobolev LocalCoreTransport CoreProfileExpansion
open GlobalBackgroundForces MixedLinearity TorusSolenoidal TorusSobolev
open SmoothSobolev SobolevLens SobolevTranslation TorusSmooth TranslatedInteractions
open LargePeriodicStationarity
open scoped Topology

abbrev Plane := ℝ × ℝ

theorem compact_translate {V : Type*} [Zero V] {f : Plane → V}
    (hc : HasCompactSupport f) (z : Plane) : HasCompactSupport (translate z f) := by
  convert hc.comp_homeomorph (Homeomorph.addRight (-z)) using 1
  funext p
  change f (p-z) = f (p + -z)
  rw [sub_eq_add_neg]

theorem transport_compact_right {U w : Plane → Plane} (hc : HasCompactSupport w) :
    HasCompactSupport (transport U w) := by
  apply hc.mono'
  intro p hp
  by_contra hn
  apply hp
  simp [transport, fderiv_of_notMem_tsupport ℝ hn]

theorem transport_compact_left {U w : Plane → Plane} (hc : HasCompactSupport w) :
    HasCompactSupport (transport w U) := by
  apply hc.mono'
  intro p hp
  by_contra hn
  apply hp
  simp [transport, image_eq_zero_of_notMem_tsupport hn]

theorem gradient_compact {γ : Plane → ℝ} (hc : HasCompactSupport γ) :
    HasCompactSupport (planarGradient γ) :=
  (hc.fderiv_apply ℝ (1,0)).comp₂_left (hc.fderiv_apply ℝ (0,1)) rfl

theorem periodize_gradient {L : ℝ} (hL : 0 < L) {γ : Plane → ℝ}
    (hc : HasCompactSupport γ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) :
    periodizeVector L (planarGradient γ) = planarGradient (periodize L γ) := by
  funext p
  apply Prod.ext
  · exact (fderiv_periodize_apply hL hc hγ p (1,0)).symm
  · exact (fderiv_periodize_apply hL hc hγ p (0,1)).symm

/-- A physical identity modulo a compact scalar potential passes to the
periodic problem without replacing either convection term. -/
theorem periodic_mixed_of_gradient {L : ℝ} (hL : 0 < L)
    (U w : Plane → Plane) (γ : Plane → ℝ) (d : Plane)
    (hc : HasCompactSupport w) (hγc : HasCompactSupport γ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (hp : ∀ p n, U (p + shift L n) = U p)
    (heq : ∀ p, physicalMixed U w p = fderiv ℝ w p d + planarGradient γ p)
    (p : Plane) :
    physicalMixed U (periodizeVector L w) p =
      fderiv ℝ (periodizeVector L w) p d + planarGradient (periodize L γ) p := by
  unfold physicalMixed
  rw [transport_periodize_right hL hc hw hp,
    transport_periodize_left hL hc (hU.differentiable (by simp)) hp,
    ← congrFun (periodizeVector_add hL (transport_compact_right hc)
      (transport_compact_left hc)) p]
  have hfun : (fun q => transport U w q + transport w U q) =
      fun q => fderiv ℝ w q d + planarGradient γ q := funext heq
  rw [hfun, periodizeVector_add hL (hc.fderiv_apply ℝ d) (gradient_compact hγc),
    periodize_gradient hL hγc hγ, fderiv_periodizeVector_apply hL hc hw]

/-- The actual Sobolev Leray projection annihilates the proved gradient.
The remaining directional derivative is solenoidal and is unchanged by
the projection. -/
theorem projectedMixed_eq_directional_mod_gradient (m : ℕ) (U w : Plane → Plane)
    (γ : Plane → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p)
    (hγp : ∀ p n, γ (p + shift 1 n) = γ p)
    (hdiv : ∀ p, divergence w p = 0) (d : Plane)
    (hmixed : ∀ p, physicalMixed U w p = fderiv ℝ w p d + planarGradient γ p) :
    projectedMixed m U w hU hw hUp hwp =
      directionalSobolev m (ofPeriodicPlanar w hw hwp) d := by
  have he : physicalMixed U w = fun p => planarDirectional w d p + planarGradient γ p :=
    funext hmixed
  unfold projectedMixed
  rw [planarSobolev_congr m _ _ _
    ((planarDirectional_contDiff w hw d).add (planarGradient_contDiff hγ)) _
    (fun p n => congrArg₂ (· + ·) (planarDirectional_periodic w hwp d p n)
      (planarGradient_periodic hγp p n)) he]
  rw [planarSobolev_add m (planarDirectional w d) (planarGradient γ)
    (planarDirectional_contDiff w hw d) (planarGradient_contDiff hγ)
    (planarDirectional_periodic w hwp d) (planarGradient_periodic hγp),
    map_add, projection_planarGradient m γ hγ hγp, add_zero]
  unfold planarSobolev
  rw [← vectorDirectional_ofPeriodicPlanar]
  exact projection_directionalSobolev m _
    (ofPeriodicPlanar_hasZeroDivergence w hw hwp hdiv) d

/-- The concrete small vortex of the construction rotates without
deformation inside a rigid core. The assertion is for the actual full
projected interaction on the periodic Sobolev space. -/
theorem projected_small_on_rotation_core (m : ℕ) {R : ℝ} (hR : 0 < R)
    (U : Plane → Plane) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (hUp : ∀ p n, U (p + shift 1 n) = U p) (c z : Plane)
    (hcore : ∀ p ∈ tsupport (translate z (Cutoff.smallW R)),
      U =ᶠ[𝓝 p] RigidCore.rotationField c) :
    projectedMixed m U (centeredVortex 1 R z) hU
      (centeredVortex_contDiff zero_lt_one hR z) hUp (centeredVortex_shift 1 R z) =
      directionalSobolev m (centeredSmooth hR z) (RigidCore.J (z-c)) := by
  let γ := translate z (RigidCore.potential (Cutoff.seedCoefficient R) (R ^ 2))
  have hγ : ContDiff ℝ (⊤ : ℕ∞) γ :=
    translate_contDiff z (RigidCore.potential_contDiff (Cutoff.seedCoefficient_contDiff R) _)
  have hγc : HasCompactSupport γ := compact_translate
    (RigidCore.potential_compact hR (fun _ h => Cutoff.seedCoefficient_zero h)) z
  apply projectedMixed_eq_directional_mod_gradient m U (centeredVortex 1 R z)
    (periodize 1 γ) hU (centeredVortex_contDiff zero_lt_one hR z)
    (contDiff_periodize zero_lt_one hγc hγ) hUp (centeredVortex_shift 1 R z)
    (periodize_shift 1 γ) (centeredVortex_divergence zero_lt_one hR z)
    (RigidCore.J (z-c))
  exact periodic_mixed_of_gradient zero_lt_one U (translate z (Cutoff.smallW R)) γ
    (RigidCore.J (z-c)) (compact_translate (Cutoff.smallW_hasCompactSupport hR) z)
    hγc hU (translate_contDiff z (Cutoff.smallW_contDiff R)) hγ hUp
    (RigidCore.mixed_on_rotation_core_eq_directional_gradient
      (Cutoff.seedCoefficient_contDiff R) (R ^ 2) U c z hcore)

/-- The same rigid transport identity for the radial cutoff used in the
large and medium profiles. It has its own compact pressure potential,
formed from the medium cutoff rather than from the seed coefficient. -/
theorem projected_large_on_rotation_core (m : ℕ) {a : ℝ} (ha : 0 < a)
    (U : Plane → Plane) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (hUp : ∀ p n, U (p + shift 1 n) = U p) (c z : Plane)
    (hcore : ∀ p ∈ tsupport (RadialCutoffs.largeV false a z.1 z.2),
      U =ᶠ[𝓝 p] RigidCore.rotationField c) :
    projectedMixed m U (PeriodicCutoffs.periodicLarge false a z) hU
      (PeriodicCutoffs.periodicLarge_contDiff false ha z) hUp (PeriodicCutoffs.periodicLarge_periodic false a z) =
      directionalSobolev m (PeriodicCutoffs.largeSmooth false ha z) (RigidCore.J (z-c)) := by
  let γ := translate z (RigidCore.potential (RadialCutoffs.rho false a) ((5*a) ^ 2))
  have hγ : ContDiff ℝ (⊤ : ℕ∞) γ :=
    translate_contDiff z (RigidCore.potential_contDiff (RadialCutoffs.rho_contDiff false ha) _)
  have hγc : HasCompactSupport γ := compact_translate
    (RigidCore.potential_compact (show 0 < 5*a by positivity)
      (fun s hs => RadialCutoffs.rho_eq_zero false (by nlinarith))) z
  apply projectedMixed_eq_directional_mod_gradient m U (PeriodicCutoffs.periodicLarge false a z)
    (periodize 1 γ) hU (PeriodicCutoffs.periodicLarge_contDiff false ha z)
    (contDiff_periodize zero_lt_one hγc hγ) hUp (PeriodicCutoffs.periodicLarge_periodic false a z)
    (periodize_shift 1 γ) (PeriodicCutoffs.periodicLarge_divergence false ha z) (RigidCore.J (z-c))
  exact periodic_mixed_of_gradient zero_lt_one U (RadialCutoffs.largeV false a z.1 z.2) γ
    (RigidCore.J (z-c)) (RadialCutoffs.largeV_hasCompactSupport false ha z.1 z.2)
    hγc hU (RadialCutoffs.largeV_contDiff false ha z.1 z.2) hγ hUp
    (RigidCore.mixed_on_rotation_core_eq_directional_gradient
      (RadialCutoffs.rho_contDiff false ha) ((5*a) ^ 2) U c z hcore)

end ControlFoundations.RigidPeriodic
