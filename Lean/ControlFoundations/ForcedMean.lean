module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.InvisibleForce
public import ControlFoundations.PhysicalMatching

/-!
# The full vector mean and exact observation of constants

In the weak formulation, both real coordinate equations come from
constant test velocities. Here we identify them with the single complex
vector identity in the statement, including the Bochner integral of the
prescribed mean. The identity holds at every time.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForcedMean

open Set MeasureTheory FlowAnalysis Registry Momentum
open scoped ComplexConjugate

variable {r : ℕ} {T ν : ℝ} {f u : ℝ → L2} {u₀ target : L2}
  {ω : Set Torus} {g : Fin 2 → C(Torus,Plane)} {c : Fin 2 → ℝ → ℝ}

theorem real_mean {v : L2} (hv : IsReal v) (i : Fin 2) :
    ((mean v i).re : ℂ) = mean v i := by
  apply Complex.conj_eq_iff_re.mp
  rw [mean,← integral_conj]
  exact integral_congr_ae (hv i)

def meanCLM : L2 →L[ℝ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    (PiLp.proj 2 (fun _ : Fin 2 => ℂ) i).comp PhysicalObservations.meanMap

theorem meanCLM_apply (v : L2) : meanCLM v = mean v := by
  funext i
  exact congrArg (fun z : FourierLeray.Coefficient => z i) (PhysicalObservations.meanMap_apply v)

theorem integrable_force (hf : MemL2Hs r T f) : IntegrableOn f (Icc 0 T) := by
  obtain ⟨v,hv,he⟩ := ForceBochner.memL2Hs_iff.mp hf
  let : IsFiniteMeasure (volume.restrict (Icc 0 T)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hi := (hv.continuousLinearMap_comp
    (PeriodRealSobolev.inclusion period_pos (r : ℝ) (Nat.cast_nonneg r))).integrable
      (by norm_num)
  exact hi.congr he

theorem integrable_mean (hf : MemL2Hs r T f) :
    IntegrableOn (fun t => mean (f t)) (Icc 0 T) := by
  simpa only [meanCLM_apply,IntegrableOn] using meanCLM.integrable_comp (integrable_force hf)

theorem integral_mean_apply (hf : PrescribedForce r T f) (i : Fin 2)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..t, mean (f s)) i =
      (((∫ s in (0 : ℝ)..t, (mean (f s) i).re) : ℝ) : ℂ) := by
  let e : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hi := (integrable_mean hf.1).mono_set
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1,
    ← integral_complex_ofReal]
  refine (e.integral_comp_comm hi).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hf.2] with s hs
  exact (real_mean hs i).symm

/-- The mean is independent of both controls, also for time-dependent
non-solenoidal prescribed forces of nonzero spatial mean. -/
theorem balance (hg : Profiles ω g) (hf : PrescribedForce r T f)
    (hu : Solution ν T u₀ (totalForce f g c) u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    mean (u t) = mean u₀ + (∫ s in (0 : ℝ)..t, mean (f s)) := by
  have h₀ : IsReal u₀ := hu.initial ▸ (hu.solenoidal 0 ⟨le_rfl,ht.1.trans ht.2⟩).1
  funext i
  rw [Pi.add_apply,integral_mean_apply hf i ht,
    ← real_mean (hu.solenoidal t ht).1 i,coordinate_mean_balance hg c hu i t ht,
    Complex.ofReal_add,real_mean h₀ i]

theorem sameProjection_iff {v w : L2} (hv : IsReal v) (hw : IsReal w) :
    SameProjection WeakControl.constants v w ↔ mean v = mean w := by
  constructor
  · intro h
    funext i
    have he := h _ (Submodule.subset_span (mem_range_self i))
    rw [pairing_coordinate,pairing_coordinate] at he
    rw [← real_mean hv i,he,real_mean hw i]
  · intro h
    have he : WeakControl.constants ≤ (observation v - observation w).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change pairing v (toL2 (constantField (direction i))) -
        pairing w (toL2 (constantField (direction i))) = 0
      rw [pairing_coordinate,pairing_coordinate,h,sub_self]
    exact fun e he' => sub_eq_zero.mp
      (show pairing v e - pairing w e = 0 from he he')

theorem terminal_iff (hT : 0 ≤ T) (hg : Profiles ω g) (hf : PrescribedForce r T f)
    (hu : Solution ν T u₀ (totalForce f g c) u) (hy : Velocity target) :
    SameProjection WeakControl.constants (u T) target ↔
      mean target = mean u₀ + (∫ s in (0 : ℝ)..T, mean (f s)) := by
  rw [sameProjection_iff (hu.solenoidal T ⟨hT,le_rfl⟩).1 hy.1,
    balance hg hf hu (show T ∈ Icc 0 T from ⟨hT,le_rfl⟩),eq_comm]

end ControlFoundations.ForcedMean
