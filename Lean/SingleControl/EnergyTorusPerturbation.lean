module

public import SingleControl.EnergyTorusDriven

/-! # Exact perturbation equation and existence on a driven Euler arc -/

@[expose] public noncomputable section
namespace SingleControl.Energy.Torus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open PhysicalQuadratic CoreTransportSobolev ViscousProfiles PhysicalScaling
open PhysicalHydrodynamicRemainder PhysicalForcedReference
open PhysicalControlReachability (rhs)
open CanonicalLinearizedProjection (Family)
open ScalarForcing.Coast

variable {F : Family} {u : SmoothField} {ν h δ : ℝ} {Y : ℝ → SmoothField}

def rapid (F : Family) (δ : ℝ) : Family :=
  reparam F (fun t => t/δ) (by fun_prop) ((δ⁻¹)^2)

theorem rapid_value (F : Family) (δ t : ℝ) :
    field (rapid F δ) t = (δ⁻¹)^2 • field F (t/δ) := rfl

/-- Lift the smooth force to the short time scale with the quadratic factor. -/
def accelerated (D : SmoothForcedEvolution.Data ν) (F : Family)
    (Y : ℝ → SmoothField) (u : SmoothField) (δ : ℝ) : ℝ → SmoothField :=
  D.curve (δ⁻¹ • Y 0 + u) (rapid F δ)

def perturbation (D : SmoothForcedEvolution.Data ν) (F : Family)
    (Y : ℝ → SmoothField) (u : SmoothField) (δ : ℝ) : ℝ → SmoothField :=
  remainder Y (accelerated D F Y u δ) δ

theorem initial (D : SmoothForcedEvolution.Data ν) (F : Family)
    (Y : ℝ → SmoothField) (u : SmoothField) (δ : ℝ) :
    perturbation D F Y u δ 0 = u := by
  rw [perturbation,remainder,accelerated,mul_zero,D.initial,add_sub_cancel_left]

theorem viscous (D : SmoothForcedEvolution.Data ν) (hY : Driven F h Y)
    (hh : 0 < h) (hu : u ∈ solenoidalFields) (hδ : 0 < δ) :
    Viscous ν h δ Y (perturbation D F Y u δ) := by
  let w := δ⁻¹ • Y 0 + u
  let G := rapid F δ
  have hw : w ∈ solenoidalFields := solenoidalFields.add_mem
    (solenoidalFields.smul_mem _ (hY.sol 0 (left_mem_Icc.mpr hh.le))) hu
  refine ⟨fun t ht => solenoidalFields.sub_mem (D.divergence w hw G (δ*t) (mul_nonneg hδ.le ht.1))
    (solenoidalFields.smul_mem _ (hY.sol _ ht)),?_⟩
  intro n t ht
  have hd := D.hasDerivAt w hw G n (δ*t) (mul_nonneg hδ.le ht.1)
  have hf : field G (δ*t) = (δ⁻¹)^2 • field F t := by
    rw [show G = rapid F δ from rfl,rapid_value,mul_div_cancel_left₀ _ hδ.ne']
  rw [hf] at hd
  have hv := remainder_hasDerivAt n Y (D.curve w G) δ t _ _ (hY.deriv n t ht) hd
  have he := perturbationResidual_eq_zero n Y (D.curve w G) hδ.ne' ν t _ _
    ((δ⁻¹)^2 • realize n (field F t))
    ((-ν) • viscousSobolev n (Y t) (smooth _) (periodic _)) (hY.deriv n t ht) hd
    (by rw [navierStokesResidual,rhs,
          PhysicalPhaseSpace.projection_realize _ _ (solenoidalFields.smul_mem _ (hY.force t ht)),map_smul]
        abel)
    (by rw [scaledAuxiliaryForce,sub_add_cancel,neg_smul,add_neg_cancel,smul_zero,add_zero])
  let z := perturbation D F Y u δ t
  let r := δ • rhs n ν (D.curve w G (δ*t)) ((δ⁻¹)^2 • field F t) -
    δ⁻¹ • (realize n (field F t) - selfConvection n (Y t) (smooth _) (periodic _))
  change r + projectedMixed n (Y t) z (smooth _) (smooth _) (periodic _) (periodic _) +
    δ • (ν • viscousSobolev n z (smooth _) (periodic _)) +
    δ • selfConvection n z (smooth _) (periodic _) -
    (-ν) • viscousSobolev n (Y t) (smooth _) (periodic _) = 0 at he
  have hr : (-ν) • viscousSobolev n (Y t) (smooth _) (periodic _) -
      projectedMixed n (Y t) z (smooth _) (smooth _) (periodic _) (periodic _) +
      δ • SmoothFreeEvolution.rhs n ν z = r := by
    unfold SmoothFreeEvolution.rhs
    rw [neg_smul ν,neg_smul,smul_sub,smul_neg]
    rw [neg_smul ν] at he
    linear_combination (norm := abel) -he
  rw [hr]
  exact hv

/-- Existence on the reverse arc follows by passing to the limit in
the residual equation, using the time-reflected force. -/
theorem affine (D : SmoothForcedEvolution.Data ν) (hν : 0 ≤ ν)
    (hh : 0 < h) (hY : Driven F h Y) (v : SmoothField) (hv : v ∈ solenoidalFields) :
    ∃ W : ℝ → SmoothField, Affine ν h Y W ∧ W 0 = v := by
  let V (k : ℕ) := perturbation D F Y v ((k:ℝ)+1)⁻¹
  have hi : ∀ k, V k 0 = v := fun _ => initial D F Y _ _
  have he : ∀ k : ℕ, Viscous ν h ((k:ℝ)+1)⁻¹ Y (V k) :=
    fun k => viscous D hY hh hv (by positivity)
  have hb := all_bounds hν hh hY.background v V hi he
  have hc := viscous_cauchy hν hh hY.background v V hi hb he
  exact of_limit hν hh hY.background v V hi (fun k => (he k).sol) hc hb
    (fun k n t ht => ((he k).deriv n t ht).hasDerivWithinAt)

end SingleControl.Energy.Torus
