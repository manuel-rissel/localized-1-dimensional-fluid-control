module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SobolevObservations
public import ControlFoundations.WeakTest

/-!
# Reduction from rough to smooth targets

The smooth approximation already has every requested observation and
the right mean. Thus only the norm tolerances are added when passing
from a smooth target to a general one. The same control and energy
solution work, with no limiting operation on time coefficients.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SmoothTargetReduction

open Set FlowAnalysis Registry RealSmoothSobolev SobolevObservations

attribute [local irreducible] TorusSobolev.HasOrder

theorem smooth_memHs (r : ℕ) {v : C(Torus,Registry.Plane)} (hs : IsSmooth v) :
    MemHs r (toL2 v) := by
  rw [WeakTest.toL2_spatial v hs]
  exact (SobolevNorm.memHs_iff r _).mpr
    ⟨PeriodRealSobolev.realize period_pos (r : ℝ) (WeakTest.spatial v hs),
      PeriodRealSobolev.realize_underlying _ _ _⟩

/-- Classical smooth velocities are admissible weak test targets. -/
theorem smooth_velocity {v : C(Torus,Registry.Plane)} (hs : IsSmooth v)
    (hd : ∀ x, divergence (lift v) x = 0) : Velocity (toL2 v) := by
  let w := WeakTest.spatial v hs
  let z := (PeriodGeometry.rescale period_pos).symm w
  have hz : ∀ p, PhysicalStress.divergence (z : Registry.Plane → Registry.Plane) p = 0 :=
    fun p => (PeriodControl.divergence_normalize period_pos w p).trans (hd _)
  have hw : PeriodGeometry.pullback period_pos w = period • z := by
    have h := PeriodGeometry.pullback_rescale period_pos z
    rwa [show PeriodGeometry.rescale period_pos z = w from
      (PeriodGeometry.rescale period_pos).apply_symm_apply w] at h
  have he : PeriodL2.pullback period_pos (toL2 v) =
      period • (realize 0 z).val := by
    rw [WeakTest.toL2_spatial v hs,PeriodL2.pullback_smooth period_pos _ 0]
    change (realize 0 (PeriodGeometry.pullback period_pos w)).val = _
    rw [hw,map_smul]
    rfl
  constructor
  · apply (PeriodL2.isReal_pullback_iff period_pos _).mp
    rw [he]
    exact PeriodL2.unit_isReal_smul period (RealSobolevReality.realize_isReal 0 z)
  · apply EnergyClass.registry_solenoidal
    apply (PeriodWeakDivergence.isWeaklySolenoidal_pullback_iff period_pos _).mp
    rw [he]
    apply PeriodWeakDivergence.unit_isWeaklySolenoidal_smul
    apply TorusWeakDivergence.isWeaklySolenoidal_of_leray_eq_self
    exact TorusSolenoidal.leray_ofPeriodicPlanar_of_divergence_zero z
      (smooth _) (periodic _) hz

/-- Transitivity of exact observation with addition of Sobolev errors.
The two Hʳ membership witnesses are used before invoking the triangle
inequality, so no nonsummable series is treated as an error of zero. -/
theorem terminal_trans {r : ℕ} {E : Submodule ℝ L2} {ε δ : ℝ} {x y z : L2}
    (hx : Terminal r ε E x y) (hy : Terminal r δ E y z) :
    Terminal r (ε + δ) E x z := by
  obtain ⟨a,ha⟩ := (SobolevNorm.memHs_iff r _).mp hx.2.1
  obtain ⟨b,hb⟩ := (SobolevNorm.memHs_iff r _).mp hy.2.1
  change forget r a = x-y at ha
  change forget r b = y-z at hb
  have he : forget r (a+b) = x-z := by rw [map_add,ha,hb]; abel
  refine ⟨hx.1,?_,?_,fun e h => (hx.2.2.2 e h).trans (hy.2.2.2 e h)⟩
  · rw [← he]
    exact SobolevNorm.memHs r (a+b)
  · calc
      hsNorm r (x-z) = period * ‖a+b‖ := by rw [← he,hsNorm_eq]
      _ ≤ period * (‖a‖ + ‖b‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) period_pos.le
      _ = hsNorm r (x-y) + hsNorm r (y-z) := by rw [mul_add,← ha,← hb,hsNorm_eq,hsNorm_eq]
      _ < ε + δ := add_lt_add hx.2.2.1 hy.2.2.1

/-- All other parameters, including the prescribed force and the rough
initial velocity, have the prescribed regularity. -/
def SmoothTargetStatement (ω : Set Torus) : Prop :=
  ∃ g : Fin 2 → C(Torus,Registry.Plane), Profiles ω g ∧
    ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ r : ℕ,
    ∀ f : ℝ → L2, PrescribedForce r T f →
    ∀ u₀ : L2, Velocity u₀ → ∀ v : C(Torus,Registry.Plane), IsSmooth v →
    (∀ x, divergence (lift v) x = 0) →
    mean (toL2 v) = mean u₀ + (∫ t in (0 : ℝ)..T, mean (f t)) →
    ∀ ε : ℝ, 0 < ε →
    ∀ E : Submodule ℝ L2, FiniteDimensional ℝ E → (∀ e ∈ E, Velocity e) →
    ∃ c : Fin 2 → ℝ → ℝ, Admissible T c ∧
      ∃ u : ℝ → L2, Solution ν T u₀ (totalForce f g c) u ∧
        Terminal r ε E (u T) (toL2 v)

theorem main_iff_smooth_target (ω : Set Torus) :
    PairControllability ω ↔ SmoothTargetStatement ω := by
  constructor
  · rintro ⟨g,hg,h⟩
    refine ⟨g,hg,?_⟩
    intro ν T hν hT r f hf u₀ hu v hs hd hm
    exact h ν T hν hT r f hf u₀ (toL2 v) hu (smooth_velocity hs hd)
      (smooth_memHs r hs) hm
  · rintro ⟨g,hg,h⟩
    refine ⟨g,hg,?_⟩
    intro ν T hν hT r f hf u₀ target hu ht hreg hm ε hε E hE hV
    obtain ⟨v,hs,hd,hmean,hclose⟩ :=
      smooth_exact_observations r E ht hreg (ε/2) (half_pos hε)
    obtain ⟨c,hc,u,hsln,hend⟩ := h ν T hν hT r f hf u₀ hu v hs hd
      (hmean.trans hm) (ε/2) (half_pos hε) E hE hV
    refine ⟨c,hc,u,hsln,?_⟩
    simpa only [add_halves] using terminal_trans hend hclose

end ControlFoundations.SmoothTargetReduction
