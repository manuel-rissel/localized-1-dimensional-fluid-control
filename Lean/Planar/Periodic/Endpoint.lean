module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Periodic.Rough
public import ControlFoundations.SobolevLimit
public import ControlFoundations.SobolevDissipation

/-!
# Terminal H¹ regularity with an energy-class drive

Appendix A and (2.7). The spatial Fourier lower bound passes the delayed
enstrophy estimate to the L² limit at each positive time, including the
right endpoint. Continuous scalar forcing preserves the energy hypothesis.
The argument uses the approximation estimates of ControlFoundations.DelayedBounds
and adapts ControlFoundations.TotalForceRegularity (Apache-2.0) to order zero.
-/

@[expose] public section
noncomputable section
namespace Planar.Periodic

open Set Filter MeasureTheory FlowAnalysis ControlFoundations
open ControlFoundations.Registry
open ControlFoundations.PhysicalObservations (physical realization realization_realize)
open ControlFoundations.SobolevObservations (forget)
open FlowAnalysis.RealSmoothSobolev (realize)
open scoped Topology ComplexConjugate

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1800000

variable {ν T : ℝ} {x : L2} {f u : ℝ → L2}

/-- A single bound controls the H¹ norms at all times of the delayed
closed interval. Summability of the actual Fourier series is included. -/
theorem delayed_uniform_order_one (d : DelayedBounds.Data 1 ν T x f u)
    (hν : 0 < ν) {b : ℝ} (hb : b ∈ Ioc 0 T) :
    ∃ B : ℝ, ∀ t ∈ Icc b T, MemHs 1 (u t) ∧ hsNorm 1 (u t) ^ 2 ≤ B := by
  obtain ⟨B,hB,h⟩ := d.bounds hν le_rfl hb
  refine ⟨(period ^ 2)^2 * B, ?_⟩
  intro t ht
  let z : ℕ → L2 := fun n => physical ((d.v n).state t)
  have hz : ∀ n, MemHs 1 (z n) := by
    intro n
    unfold z
    rw [← realization_realize 1]
    exact SobolevNorm.memHs 1 (PeriodRealSobolev.rescale period_pos ((1:ℕ) : ℝ)
      (realize 1 ((d.v n).state t)))
  have hc : Tendsto z atTop (𝓝 (u t)) :=
    d.energy.tendsto_at (Icc_subset_Icc_left hb.1.le ht)
  have hlim : liminf (fun n => ENNReal.ofReal (hsNorm 1 (z n) ^ 2)) atTop ≤
      ENNReal.ofReal ((period ^ 2)^2 * B) := by
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards with n
    apply ENNReal.ofReal_le_ofReal
    unfold z
    rw [SobolevLimit.hsNorm_physical, mul_pow]
    exact mul_le_mul_of_nonneg_left ((h n).1 t ht) (sq_nonneg _)
  have hlower := SobolevLimit.lower 1 hz hc (hlim.trans_lt ENNReal.ofReal_lt_top).ne
  exact ⟨hlower.1, (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (sq_nonneg _) hB)).mp (hlower.2.trans hlim)⟩

/-- No derivatives of the uncontrolled force or the added profile are
needed to preserve square integrability and reality at this order. -/
theorem energy_add_profile (hf : MemL2Hs 0 T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (W : C(Torus, Registry.Plane)) {α : ℝ → ℝ} (hc : Continuous α) :
    MemL2Hs 0 T (fun t => f t + α t • toL2 W) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t + α t • toL2 W)) := by
  have ha : Continuous (fun t => α t • toL2 W) := hc.smul continuous_const
  have hm : MemLp (fun t => α t • toL2 W) 2 (volume.restrict (Icc 0 T)) := by
    apply (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mpr
    exact ContinuousOn.integrableOn_compact isCompact_Icc (ha.norm.pow 2).continuousOn
  have hsum : MemLp (fun t => f t + α t • toL2 W) 2 (volume.restrict (Icc 0 T)) :=
    (EnergyApproximation.memLp_data hf).add hm
  constructor
  · refine ⟨hsum.aestronglyMeasurable, Eventually.of_forall (fun _ => SobolevNorm.memHs_zero _), ?_⟩
    simp only [SobolevNorm.hsNorm_zero, ordinaryL2Norm, mul_pow]
    exact ((memLp_two_iff_integrable_sq_norm hsum.aestronglyMeasurable).mp hsum).const_mul _
  · filter_upwards [hr] with t ht
    intro i
    have hp : (fun q => (f t + α t • toL2 W) i q) =ᵐ[haar]
        (fun q => f t i q + (α t • toL2 W) i q) :=
      Lp.coeFn_add (f t i) ((α t • toL2 W) i)
    have hs : (fun q => (α t • toL2 W) i q) =ᵐ[haar]
        (fun q => α t • toL2 W i q) := Lp.coeFn_smul (α t) (toL2 W i)
    filter_upwards [hp,hs,ht i,Momentum.toL2_component_ae W i] with q hq hq' h₁ h₂
    simp only [hq,hq',map_add,h₁,Complex.real_smul,h₂,map_mul,Complex.conj_ofReal]

/-- For every input the same solution admits a terminal velocity in the
actual order-one observation space and has the prescribed final mean.
The theorem supplies this endpoint independently of the controllability
problem of choosing an input to place it near a given target. -/
theorem controlled_endpoint (hν : 0 < ν) (hT : 0 < T) (hx : Velocity x)
    (hf : MemL2Hs 0 T f) (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (W : C(Torus, Registry.Plane)) (hW : (∫ q, W q ∂haar) = 0)
    {α : ℝ → ℝ} (hc : Continuous α) :
    ∃ u, Solution ν T x (fun t => f t + α t • toL2 W) u ∧
      (∀ b ∈ Ioc (0:ℝ) T, ∃ B : ℝ, ∀ t ∈ Icc b T,
        MemHs 1 (u t) ∧ hsNorm 1 (u t) ^ 2 ≤ B) ∧
      (∀ b ∈ Ioc (0:ℝ) T, (∀ᵐ t ∂volume.restrict (Icc b T), MemHs 2 (u t)) ∧
        IntegrableOn (fun t => hsNorm 2 (u t) ^ 2) (Icc b T)) ∧
      ∃ y : V 1, forget 1 y.val = u T ∧
        mean (forget 1 y.val) = mean x + (∫ t in (0:ℝ)..T, mean (f t)) := by
  obtain ⟨hf',hr'⟩ := energy_add_profile hf hr W hc
  obtain ⟨u,hu,⟨d⟩⟩ := order_one_data hν hT hx hf' hr'
  obtain ⟨_,hB⟩ := delayed_uniform_order_one d hν (show T ∈ Ioc (0:ℝ) T from ⟨hT,le_rfl⟩)
  obtain ⟨y,hy⟩ := (mem_V_iff 1 (u T)).mpr
    ⟨hu.solenoidal T (right_mem_Icc.mpr hT.le), (hB T ⟨le_rfl,le_rfl⟩).1⟩
  have hw : mean (toL2 W) = 0 := by
    funext i
    rw [Momentum.mean_toL2, hW]
    fin_cases i <;> simp [component]
  have hmean : ∀ t, mean (f t + α t • toL2 W) = mean (f t) := by
    intro t
    rw [← ForcedMean.meanCLM_apply, map_add, map_smul, ForcedMean.meanCLM_apply,
      ForcedMean.meanCLM_apply, hw, smul_zero, add_zero]
  refine ⟨u,hu,fun _ hb => delayed_uniform_order_one d hν hb,
    fun _ hb => d.higher hν le_rfl hb, y,hy,?_⟩
  rw [hy, energy_mean hT hx hf' hr' hu]
  simp only [hmean]

end Planar.Periodic
