module
public import SingleControl.UniformPeriodicFixed

/-! # Moving from physical viscosity intervals to a single equation on a fixed horizon -/

@[expose] public noncomputable section
namespace SingleControl.UniformPeriodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.ForcedEvolution (phase)
open ControlFoundations.PhysicalObservations (realization realization_realize physical)
open PhysicalPhaseSpace (smoothStates solenoidalFields mem_smoothStates_iff)
open RealSmoothSobolev (SmoothField realize smooth periodic)
open TorusSobolev (Sobolev)
open UniformReturn
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
open PhysicalForcedReference (Reference field)
open EnergyApproximation (velocity drive memLp_data memLp_family)
open Planar.Periodic (order_one_unique order_one_data energy_existence)
variable {ν T R B M t d a b l L : ℝ} {x y : L2} {f g u v : ℝ → L2}

open TorusEvolution (Load normalized force load_exists recover_force scaled_solution
  velocity_mul normalized_ae force_mem)

theorem sample_cost (hf : Input T f) (hν : 0 < ν) (d : ℝ) :
    (∫ t in Icc 0 d, ‖(Icc 0 T).indicator f (ν⁻¹*t)‖^2) ≤ ν * cost T f := by
  let w := (Icc 0 T).indicator f
  have hw : MemLp w 2 volume := (memLp_indicator_iff_restrict measurableSet_Icc).mpr hf.lp
  have hq : MemLp (fun t => w (ν⁻¹*t)) 2 volume := by
    simpa only [zero_add] using TorusEvolution.affine_mem 0 (inv_pos.mpr hν) hw
  have hq' : Integrable (fun t => ‖w (ν⁻¹*t)‖^2) volume :=
    (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq
  refine (setIntegral_le_integral hq' (Eventually.of_forall fun t => sq_nonneg _) (s := Icc 0 d)).trans_eq ?_
  rw [Measure.integral_comp_mul_left (fun s => ‖w s‖^2) ν⁻¹,inv_inv,abs_of_pos hν,
    smul_eq_mul,cost,← integral_indicator measurableSet_Icc]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : t ∈ Icc 0 T <;> simp [w,h]

theorem normalized_cost (F : Load 0 T) (hν : 0 < ν) (d : ℝ) :
    cost d (force (normalized d 0 hν F)) ≤ (ν⁻¹)^4 * (ν * cost T (force F)) := by
  have hf : Input T (force F) := ⟨force_mem F,F.property⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (sample_cost hf hν d) (by positivity))
  rw [← integral_const_mul]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [normalized_ae d 0 hν F] with t ht
  rw [ht,zero_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow,← pow_mul]
  by_cases h : ν⁻¹*t ∈ Icc 0 T
  · rw [indicator_of_mem h,indicator_of_mem h]
    rfl
  rw [indicator_of_notMem h,indicator_of_notMem h,map_zero]

theorem normal_form (hf : Input T f) (hT : 0 < T) (hν : 0 < ν) (hd : ν*T ≤ d) :
    ∃ g : ℝ → L2, Input d g ∧ cost d g ≤ (ν⁻¹)^4 * (ν * cost T f) ∧
      ∀ {x u}, Solution ν T x f u →
      ∃ v, Solution 1 d (ν⁻¹ • x) g v ∧ ∀ t ∈ Icc 0 T, u t = ν • v (ν*t) := by
  obtain ⟨F,hF⟩ := load_exists hf.mem hf.real
  let g := force (normalized d 0 hν F)
  have hg : Input d g := ⟨force_mem _,(normalized d 0 hν F).property⟩
  have he : cost T (force F) = cost T f :=
    integral_congr_ae (hF.mono fun _ h => by dsimp only; rw [h])
  refine ⟨g,hg,(normalized_cost F hν d).trans_eq (by rw [he]),?_⟩
  intro x u hu
  have hx : Velocity x := hu.initial ▸ hu.solenoidal 0 ⟨le_rfl,hT.le⟩
  obtain ⟨v,hv⟩ := hg.solve zero_lt_one ((mul_pos hν hT).trans_le hd) (velocity_mul ν⁻¹ hx)
  refine ⟨v,hv,?_⟩
  have heq : (fun t => ν^2 • g (ν*t)) =ᵐ[volume.restrict (Icc 0 T)] f := by
    refine EventuallyEq.trans ?_ hF
    simpa only [zero_add] using recover_force hν (le_refl 0) (zero_add T).le hd F
  have h := scaled_solution hν hT.le hd hv heq
  rw [smul_inv_smul₀ hν.ne'] at h
  exact fun _ ht => hf.unique hν hT hu h ht

end SingleControl.UniformPeriodic
