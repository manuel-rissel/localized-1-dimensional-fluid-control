module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SobolevDissipation

/-!
# Energy solutions on the torus of period 2π

The regularized trajectory has a smooth spatial representative for positive
times. Its value at time zero is only an L² class. The energy class and
the integrals below are statements on the full closed time interval;
only the identifications that use spatial smoothness exclude time zero.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.EnergyClass

open Set MeasureTheory FlowAnalysis ControlFoundations.Registry PeriodRealSobolev
open scoped ComplexConjugate

attribute [local irreducible] TorusSobolev.HasOrder

theorem registry_solenoidal {u : L2} (hu : PeriodWeakDivergence.IsWeaklySolenoidal period_pos u) :
    IsWeaklySolenoidal u := by
  intro φ hφ
  let ψ : PeriodWeakDivergence.SmoothScalar period := ⟨φ,hφ⟩
  have hd (i : Fin 2) (q : Torus) :
      PeriodWeakDivergence.derivative period_pos ψ i q =
      fderiv ℝ (fun x : Plane => φ (toTorus x)) (representative q) (direction i) := by
    have h := PeriodWeakDivergence.derivative_toTorus period_pos ψ i (representative q)
    change PeriodWeakDivergence.derivative period_pos ψ i (toTorus (representative q)) =
      fderiv ℝ (fun x : Plane => φ (toTorus x)) (representative q) (direction i) at h
    have he : toTorus (representative q) = q := by
      funext j
      fin_cases j <;> exact Quotient.out_eq _
    simpa only [he] using h
  have he : (∑ i : Fin 2, ∫ q, conj (PeriodWeakDivergence.derivative period_pos ψ i q) *
    u i q ∂haar) = 0 := hu ψ
  simpa only [hd] using he

variable {r ν T : ℝ} {E : Submodule ℝ (PeriodGeometry.Field period)}
  {x : Space period_pos ((0 : ℕ) : ℝ)} {y : Space period_pos r}
  (w : PeriodRoughTrajectories.Trajectory period_pos r ν E T x y)

def state (t : ℝ) : L2 := (w.state t).val
def force (t : ℝ) : L2 := PeriodL2.smooth period_pos (w.force t)

theorem state_eq {t : ℝ} (ht : 0 < t) :
    state w t = PeriodL2.smooth period_pos (w.smoothState t) := by
  change (w.state t).val = _
  rw [← w.state_matches t ht,realize_underlying]

theorem velocity {t : ℝ} (ht : 0 ≤ t) : Velocity (state w t) :=
  ⟨PeriodEnergySolution.state_isReal w ht,
    registry_solenoidal (PeriodEnergySolution.state_isWeaklySolenoidal w ht)⟩

theorem state_memHs (m : ℕ) {t : ℝ} (ht : 0 < t) : MemHs m (state w t) := by
  apply (SobolevNorm.memHs_iff m _).mpr
  exact ⟨realize period_pos (m : ℝ) (w.smoothState t),
    (realize_underlying _ _ _).trans (state_eq w ht).symm⟩

theorem dissipation_eq {t : ℝ} (ht : 0 < t) :
    dissipation (state w t) = PeriodEnergyBalance.dissipation w t :=
  (congrArg dissipation (state_eq w ht)).trans (SobolevNorm.dissipation_smooth _)

theorem power_eq (t : ℝ) :
    PeriodEnergyBalance.power w t = 2 * pairing (force w t) (state w t) := by
  rw [PeriodEnergyBalance.power,PeriodWeakTimeIntegral.testPair_apply,realize_underlying]
  rfl

theorem ae_positive (T : ℝ) : ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 < t := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (Set.countable_singleton (0 : ℝ)).ae_notMem (volume.restrict (Icc 0 T))] with t ht hn
  exact lt_of_le_of_ne ht.1 (Ne.symm (by simpa only [mem_singleton_iff] using hn))

theorem dissipation_integrable (hν : 0 < ν) :
    IntegrableOn (fun t => dissipation (state w t)) (Icc 0 T) := by
  apply (PeriodEnergyBalance.dissipation_integrableOn w hν).congr
  filter_upwards [ae_positive T] with t ht
  exact (dissipation_eq w ht).symm

theorem power_integrable :
    IntegrableOn (fun t => pairing (force w t) (state w t)) (Icc 0 T) := by
  have h := (intervalIntegrable_iff_integrableOn_Icc_of_le w.duration_pos.le).mp
    (PeriodEnergyBalance.power_intervalIntegrable w)
  apply (h.div_const 2).congr
  filter_upwards [] with t
  rw [power_eq]
  ring

theorem energy_class (hν : 0 < ν) : MemL2Hs 1 T (state w) := by
  have hc : Continuous (state w) := PeriodEnergySolution.state_L2_continuous w
  refine ⟨hc.stronglyMeasurable.aestronglyMeasurable,?_,?_⟩
  · filter_upwards [ae_positive T] with t ht
    exact state_memHs w 1 ht
  · have h : IntegrableOn (fun t => ‖state w t‖ ^ 2) (Icc 0 T) :=
      PeriodEnergyBalance.energy_integrableOn w
    apply ((h.add (dissipation_integrable w hν)).const_mul (period ^ 2)).congr
    filter_upwards [ae_positive T] with t ht
    exact (SobolevNorm.hsNorm_one_sq (state_memHs w 1 ht)).symm

theorem balance (hν : 0 < ν) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖state w t‖ ^ 2 + 2 * ν * (∫ s in (0 : ℝ)..t, dissipation (state w s)) =
      ‖x.val‖ ^ 2 + 2 * (∫ s in (0 : ℝ)..t, pairing (force w s) (state w s)) := by
  have hd : (∫ s in (0 : ℝ)..t, dissipation (state w s)) =
      ∫ s in (0 : ℝ)..t, PeriodEnergyBalance.dissipation w s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with s hs
    rw [uIoc_of_le ht.1] at hs
    exact dissipation_eq w hs.1
  have he := PeriodEnergyBalance.energy_balance w hν.le ht
  simp_rw [power_eq, intervalIntegral.integral_const_mul] at he
  rw [hd]
  exact he

/-- Once the momentum identity is expressed against the physical smooth
tests, every other assertion in the independent solution definition follows
from the trajectory and positive viscosity. -/
theorem solution_of_momentum (hν : 0 < ν)
    (hm : Momentum ν T (state w) (force w)) :
    Solution ν T x.val (force w) (state w) where
  initial := congrArg Subtype.val w.initial
  continuous := (show Continuous (state w) from PeriodEnergySolution.state_L2_continuous w).continuousOn
  solenoidal := fun _ ht => velocity w ht.1
  energy_class := energy_class w hν
  momentum := hm
  dissipation_integrable := dissipation_integrable w hν
  power_integrable := power_integrable w
  balance := balance w hν

end ControlFoundations.EnergyClass
