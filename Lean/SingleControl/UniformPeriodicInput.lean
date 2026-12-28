module
public import SingleControl.UniformPeriodicSpace

/-! # Physical data and approximation by smooth solutions with uniform budgets -/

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

structure Input (T : ℝ) (f : ℝ → L2) : Prop where
  mem : MemL2Hs 0 T f
  real : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)

abbrev cost (T : ℝ) (f : ℝ → L2) := ∫ t in Icc 0 T, ‖f t‖^2

theorem Input.lp (hf : Input T f) : MemLp f 2 (volume.restrict (Icc 0 T)) :=
  memLp_data hf.mem

theorem Input.integrable (hf : Input T f) : IntegrableOn (fun t => ‖f t‖^2) (Icc 0 T) :=
  (memLp_two_iff_integrable_sq_norm hf.lp.aestronglyMeasurable).mp hf.lp

theorem Input.solve (hf : Input T f) (hν : 0 < ν) (hT : 0 < T) (hx : Velocity x) :
    ∃ u, Solution ν T x f u := energy_existence hν hT hx hf.mem hf.real

theorem Input.unique (hf : Input T f) (hν : 0 < ν) (hT : 0 < T)
    (hu : Solution ν T x f u) (hv : Solution ν T x f v) :
    EqOn u v (Icc 0 T) := order_one_unique hν hT hf.mem hf.real hu hv

theorem Input.smooth (hf : Input T f) (hν : 0 < ν) (hT : 0 < T)
    (hu : Solution ν T x f u) : Nonempty (DelayedBounds.Data 1 ν T x f u) := by
  have hx : Velocity x := hu.initial ▸ hu.solenoidal 0 ⟨le_rfl,hT.le⟩
  obtain ⟨_,_,⟨w⟩⟩ := order_one_data hν hT hx hf.mem hf.real
  exact ⟨w.v,w.initial,w.drives,
    EnergyComparison.approximation hν hT hf.lp hu w.v w.initial w.drives,w.cauchy,w.bound⟩

theorem cost_limit (hf : Input T f) {p : ℕ → ℝ → L2}
    (hp : ∀ n, MemLp (p n) 2 (volume.restrict (Icc 0 T)))
    (he : Tendsto (fun n => cost T (p n - f)) atTop (𝓝 0)) :
    Tendsto (fun n => cost T (p n)) atTop (𝓝 (cost T f)) := by
  have h := (EnergyLimit.tendsto_toLp hp hf.lp he le_rfl).norm.pow 2
  simpa only [EnergyLimit.norm_sq] using h

theorem norm_physical (v : SmoothField) : ‖physical v‖ = period * ‖realize 0 v‖ := by
  rw [← realization_realize 0,norm_realization]

theorem cost_physical (v : Reference (ν / period^2) T) :
    cost T (drive v) = period^2 * (∫ t in Icc 0 T, ‖realize 0 (field v.force t)‖^2) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [drive,norm_physical,mul_pow]

/-- Bounds are fixed before choosing the rough data. Only the tail index
depends on the actual smooth approximation. -/
theorem normalized_bounds (hf : Input T f) (w : DelayedBounds.Data 1 ν T x f u)
    (hx : ‖x‖ ≤ M) (hc : cost T f ≤ R) :
    ∀ᶠ n in atTop,
      ‖realize 0 ((w.v n).state 0)‖^2 ≤ ((M+1)/period)^2 ∧
      (∫ t in Icc 0 T, ‖realize 0 (field (w.v n).force t)‖^2) ≤ (R+1)/period^2 := by
  have hi := w.initial.norm.eventually (gt_mem_nhds (hx.trans_lt (lt_add_one M)))
  have hl := cost_limit hf (p := fun n => drive (w.v n)) (fun n => memLp_family _ _) w.drives
  filter_upwards [hi,hl.eventually (gt_mem_nhds (hc.trans_lt (lt_add_one R)))] with n hn he
  rw [cost_physical] at he
  rw [velocity,norm_physical] at hn
  constructor
  · apply pow_le_pow_left₀ (norm_nonneg _)
    rw [le_div_iff₀ period_pos,mul_comm]
    exact hn.le
  rw [le_div_iff₀ (sq_pos_of_pos period_pos),mul_comm]
  exact he.le

end SingleControl.UniformPeriodic
