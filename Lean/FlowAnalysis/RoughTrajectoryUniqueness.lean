module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LadyzhenskayaEnergyComparison
public import FlowAnalysis.DissipativeYoung

@[expose] public section

/-!
# Uniqueness from a genuinely rough L2 initial trace

The comparison coefficient is derived from Ladyzhenskaya interpolation,
and its time integrability is derived from the actual Navier–Stokes energy
balance. There is no bounded-gradient assumption at the rough initial time.
For the final uniqueness theorem the comparison trajectory's equation is
in order at least one, which supplies H1 continuity at nonswitch interior
times directly from its already stored derivative equation.
-/

noncomputable section

namespace FlowAnalysis.RoughTrajectoryUniqueness

open Set Filter MeasureTheory RealSmoothSobolev TorusSobolev TorusFourier
open PhysicalEnergy PhysicalEnergyEvolution PhysicalDifferenceEnergy PhysicalLadyzhenskaya
open PhysicalControlReachability PhysicalStress PhysicalScaling PhysicalQuadratic ViscousProfiles
open SobolevLens PhysicalSobolevLowering RealOrderPhysicalTrajectories CoreTransportSobolev
open scoped Topology

abbrev Plane := ℝ × ℝ

attribute [local irreducible] TorusSobolev.HasOrder

def coefficient (ν : ℝ) (v : SmoothField) : ℝ :=
  2 * (8 * LadyzhenskayaEnergyComparison.constant * gradientEnergy v / ν + ν)

theorem projectedMixed_abs_bound {ν : ℝ} (hν : 0 < ν) (U w : SmoothField)
    (hUd : ∀ p, divergence (U : Plane → Plane) p = 0)
    (hwd : ∀ p, divergence (w : Plane → Plane) p = 0) :
    |(inner ℂ (mixed 0 U w).val (realize 0 w).val).re| ≤
      ν * gradientEnergy w +
        (8 * LadyzhenskayaEnergyComparison.constant * gradientEnergy U / ν + ν) *
          ‖(realize 0 w).val‖ ^ 2 := by
  change |(inner ℂ
    (projectedMixed 0 U w (smooth U) (smooth w) (periodic U) (periodic w)).val
    (planarSobolev 0 w (smooth w) (periodic w)).val).re| ≤ _
  rw [projectedMixed_inner_eq_background 0 U w (smooth U) (smooth w)
    (periodic U) (periodic w) hUd hwd,
    physicalL2_inner_re]
  exact DissipativeYoung.abs_le hν
    (mul_nonneg (mul_nonneg (by norm_num) LadyzhenskayaEnergyComparison.constant_nonneg)
      (gradientEnergy_nonneg U))
    (sq_nonneg _) (gradientEnergy_nonneg w)
    (LadyzhenskayaEnergyComparison.background_pairing_sq U w)

/-- The actual same-force difference equation yields a coefficient that
depends only on the comparison field's first-derivative L2 energy. -/
theorem same_force_energy_bound {ν : ℝ} (hν : 0 < ν) (u v f : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
    2 * (inner ℂ (rhs 0 ν u f - rhs 0 ν v f).val (realize 0 (u - v)).val).re ≤
      coefficient ν v * ‖(realize 0 (u - v)).val‖ ^ 2 := by
  have hd : ∀ p, divergence (u - v : SmoothField) p = 0 := by
    intro p
    rw [ShiftedRemainderFromFree.divergence_sub, hu, hv, sub_zero]
  have heq := congrArg (fun q : Sobolev ((0 : ℕ) : ℝ) => q.val)
    (PhysicalTrajectoryUniqueness.same_force_difference_equation 0 ν u v f)
  have hh := congrArg (fun z : TorusL2 => (inner ℂ z (realize 0 (u - v)).val).re) heq
  change (inner ℂ ((rhs 0 ν u f - rhs 0 ν v f).val + (mixed 0 v (u - v)).val +
    ν • (viscosity 0 (u - v)).val + (convection 0 (u - v)).val)
      (realize 0 (u - v)).val).re = (inner ℂ 0 (realize 0 (u - v)).val).re at hh
  have ha : (inner ℂ (viscosity 0 (u - v)).val (realize 0 (u - v)).val).re =
      gradientEnergy (u - v) :=
    viscousSobolev_dissipation 0 (u - v : SmoothField) (smooth (u - v)) (periodic (u - v))
  have hb : (inner ℂ (convection 0 (u - v)).val (realize 0 (u - v)).val).re = 0 := by
    change (inner ℂ (selfConvection 0 (u - v : SmoothField) (smooth (u - v)) (periodic (u - v))).val
      (planarSobolev 0 (u - v : SmoothField) (smooth (u - v)) (periodic (u - v))).val).re = 0
    rw [selfConvection_inner_zero 0 (u - v : SmoothField)
      (smooth (u - v)) (periodic (u - v)) hd, Complex.zero_re]
  simp only [inner_add_left, Complex.add_re, inner_smul_left_eq_smul, Complex.smul_re, smul_eq_mul,
    ha, hb, inner_zero_left, Complex.zero_re, add_zero] at hh
  have hq := projectedMixed_abs_bound hν v (u - v) hv hd
  have hl := neg_le_abs (inner ℂ (mixed 0 v (u - v)).val (realize 0 (u - v)).val).re
  dsimp only [coefficient]
  linarith

/-- The genuine gradient-energy function is continuous whenever the
underlying H1 realization is continuous. Bounded derivative maps prove it. -/
theorem gradientEnergy_continuousAt {u : ℝ → SmoothField} {t : ℝ}
    (hu : ContinuousAt (fun q => realize 1 (u q)) t) :
    ContinuousAt (fun q => gradientEnergy (u q)) t := by
  have hj (j : Fin 2) : ContinuousAt (fun q =>
      coordinateL2 (ofPeriodicPlanar (u q) (smooth _) (periodic _)) j) t := by
    have he : (fun q => coordinateL2 (ofPeriodicPlanar (u q) (smooth _) (periodic _)) j) =
        (fun q => BoundedDerivative.wordDerivative 1 [j] (by simp) (realize 1 (u q))) := by
      funext q
      exact (BoundedDerivative.wordDerivative_ofSmoothVector 1 [j] (by simp)
        (ofPeriodicPlanar (u q) (smooth _) (periodic _))).symm
    rw [he]
    exact (BoundedDerivative.wordDerivative 1 [j] (by simp)).continuous.continuousAt.comp hu
  exact ((hj 0).norm.pow 2).add ((hj 1).norm.pow 2)

section Trajectory

variable {r s ν T : ℝ} {E F : Submodule ℝ SmoothField}
  {x x' : Sobolev ((0 : ℕ) : ℝ)} {y : Sobolev r} {z : Sobolev s}
  (w : RoughPhysicalTrajectories.Trajectory r ν E T x y)
  (v : RoughPhysicalTrajectories.Trajectory s ν F T x' z)

theorem coefficient_integrableOn (hν : 0 < ν) :
    IntegrableOn (fun t => coefficient ν (v.smoothState t)) (Icc 0 T) := by
  have hc : IntegrableOn (fun _ : ℝ => ν) (Icc 0 T) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  exact ((((RoughEnergyBalance.dissipation_integrableOn v hν).const_mul
    (8 * LadyzhenskayaEnergyComparison.constant)).div_const ν).add hc).const_mul 2

theorem coefficient_continuousAt (hν : 0 < ν) (horder : 1 ≤ s)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (hs : t ∉ v.switches) :
    ContinuousAt (fun q => coefficient ν (v.smoothState q)) t := by
  have hd := lower_hasDerivAt ((1 : ℕ) : ℝ) s (by simpa using horder) (v.equation t ht hs)
  have hc : ContinuousAt (fun q => realize 1 (v.smoothState q)) t := by
    simpa only [lower_realizeReal, realizeReal_nat] using hd.continuousAt
  have hg := gradientEnergy_continuousAt hc
  exact continuousAt_const.mul
    (((continuousAt_const.mul hg).div continuousAt_const hν.ne').add continuousAt_const)

theorem differenceEnergyDerivative_le (hν : 0 < ν) {t : ℝ}
    (ht : 0 < t) (hf : w.force t = v.force t) :
    PhysicalTrajectoryUniqueness.differenceEnergyDerivative w v t ≤
      coefficient ν (v.smoothState t) * PhysicalTrajectoryUniqueness.differenceEnergy w v t := by
  have h := same_force_energy_bound hν (w.smoothState t) (v.smoothState t) (v.force t)
    (w.state_divergence t ht) (v.state_divergence t ht)
  have he : (w.state t).val - (v.state t).val =
      (realize 0 (w.smoothState t - v.smoothState t)).val := by
    rw [map_sub, w.state_matches t ht, v.state_matches t ht]
    rfl
  unfold PhysicalTrajectoryUniqueness.differenceEnergyDerivative
    PhysicalTrajectoryUniqueness.differenceEnergy
  rw [hf, he]
  exact h

/-- Positive-viscosity uniqueness from an arbitrary L2 initial trace for
the actual trajectories, when the comparison equation is stored in order
at least one. No bound at zero is imposed on its higher Sobolev norms. -/
theorem state_eq_on_interval (hν : 0 < ν) (horder : 1 ≤ s)
    (hf : ∀ t ∈ Ioo 0 T, t ∉ w.switches ∪ v.switches → w.force t = v.force t)
    (hstart : w.state 0 = v.state 0) :
    ∀ t ∈ Icc 0 T, w.state t = v.state t := by
  have heq := IntegrableCoefficientGronwall.eq_zero_on_interval (w.switches ∪ v.switches)
    (PhysicalTrajectoryUniqueness.differenceEnergy_continuous w v).continuousOn
    (fun t ht hs => PhysicalTrajectoryUniqueness.differenceEnergy_hasDerivAt w v ht hs)
    (coefficient_integrableOn v hν)
    (fun t ht hs => coefficient_continuousAt v hν horder ht
      (fun h => hs (Finset.mem_union_right _ h)))
    (fun t ht hs => differenceEnergyDerivative_le w v hν ht.1 (hf t ht hs))
    (show PhysicalTrajectoryUniqueness.differenceEnergy w v 0 = 0 by
      simp [PhysicalTrajectoryUniqueness.differenceEnergy, hstart])
    (fun t _ => sq_nonneg _)
  intro t ht
  have hz := heq t ht
  unfold PhysicalTrajectoryUniqueness.differenceEnergy at hz
  have hn : ‖(w.state t).val - (v.state t).val‖ = 0 := by
    nlinarith only [hz, norm_nonneg ((w.state t).val - (v.state t).val)]
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hn))

end Trajectory

end FlowAnalysis.RoughTrajectoryUniqueness
