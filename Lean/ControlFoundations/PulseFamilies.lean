module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SmoothGluing
public import ControlFoundations.SmoothPulseContinuity
public import ControlFoundations.Localized
public import FlowAnalysis.RealOrderTargetDensity
public import FlowAnalysis.ConstructedStandardEvolution
public import FlowAnalysis.PeriodEnergySolution
public import ControlFoundations.DirectCorrection

/-!
# Continuous families near a prescribed target

Choose the last pulse length *before* choosing the control on the
preceding interval. The smooth approximation of the target bounds the
high Sobolev norm of the state entering the pulse, independently of the
length of that interval. Only the very last pulse varies with the
parameter. Its endpoint estimate is uniform on a compact parameter space.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.PulseFamilies

open Set Metric FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalActuatorCoefficients PhysicalControlWords PhysicalSobolevLowering
open RealOrderPhysicalTrajectories (realizeReal realizeReal_nat)

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Amplitude := Fin 2 → ℝ

/-- Endpoints from a smooth initial state using exactly the two specified
fields and smooth coefficients supported in the open time interval. -/
def attainable (g : Fin 2 → SmoothField) (ν T : ℝ) (r : ℕ) (v : SmoothField) :
    Set (Sobolev (r : ℝ)) :=
  {y | ∃ w : Trajectory r ν (physicalSpan g) T (realize r v) y,
    ∃ c : ℝ → Amplitude, IsAdmissible T w.switches c ∧
      ContDiff ℝ (⊤ : ℕ∞) c ∧ tsupport c ⊆ Ioo 0 T ∧
      ∀ t, w.force t = ∑ i, c t i • g i}

/-- Pointwise, prescribed-time controllability between smooth states. -/
def Approximation (g : Fin 2 → SmoothField) : Prop :=
  ∀ (ν : ℝ) (m : ℕ), 4 ≤ m → 0 < ν →
    ∀ v z : SmoothField, v ∈ solenoidalFields → z ∈ solenoidalFields →
    PhysicalMean.physicalMean z = PhysicalMean.physicalMean v →
    ∀ T ε : ℝ, 0 < T → 0 < ε →
      ∃ y ∈ attainable g ν T m v, ‖y - realize m z‖ < ε

def increment (r : ℕ) (g : Fin 2 → SmoothField) :
    Amplitude →L[ℝ] Sobolev (r : ℝ) := (synthesis r g).toContinuousLinearMap

theorem increment_apply (r : ℕ) (g : Fin 2 → SmoothField) (p : Amplitude) :
    increment r g p = realize r (∑ i, p i • g i) := by
  change synthesis r g p = _
  rw [synthesis_apply,map_sum]
  simp only [map_smul]

variable {g : Fin 2 → SmoothField} {ν T : ℝ}

set_option maxHeartbeats 1000000 in
/-- A continuous family of endpoints, uniform in the parameter. The prefix
has a single control for all parameters, despite pointwise control being
the only input from the spatial argument. -/
theorem continuous_family {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (ha : Approximation g) (hg : ∀ i, g i ∈ solenoidalFields)
    (hν : 0 < ν) (hT : 0 < T) (r : ℕ) (v : SmoothField) (hv : v ∈ solenoidalFields)
    (x : Sobolev (r : ℝ)) (hr : TorusReal.IsReal x.val)
    (hd : TorusWeakDivergence.IsWeaklySolenoidal x.val)
    (hm : TorusFourier.mean x.val = TorusFourier.mean (realizeReal (r : ℝ) v).val)
    (b : C(K,Amplitude)) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : C(K,Sobolev (r : ℝ)), (∀ p, U p ∈ attainable g ν T r v) ∧
      (∀ p, ‖U p - (x + increment r g (b p))‖ < ε) := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨z,hz,hzv,hxz⟩ := RealOrderTargetDensity.exists_smooth_same_mean_approximation
    (r : ℝ) x hr hd v hm (ε/3) he
  rw [realizeReal_nat, norm_sub_rev] at hxz
  let m := r + 4
  let n := m + 4
  have hm4 : 4 ≤ m := by unfold m; omega
  have hrm : r ≤ m := by unfold m; omega
  have hrn : r ≤ n := by unfold n; omega
  let F := fun p => ∑ i, b p i • g i
  have hF : ∀ p, F p ∈ solenoidalFields := fun p =>
    solenoidalFields.sum_mem (fun i _ => solenoidalFields.smul_mem _ (hg i))
  obtain ⟨B,hB⟩ := (isCompact_univ : IsCompact (univ : Set K)).exists_bound_of_continuousOn
    ((increment n g).continuous.comp b.continuous).continuousOn
  let M := max B (‖realize n z‖ + ε/3)
  have hM : 0 ≤ M := le_trans (by positivity) (le_max_right _ _)
  have hFM (p : K) : ‖realize n (F p)‖ ≤ M := by
    rw [show realize n (F p) = increment n g (b p) from (increment_apply _ _ _).symm]
    exact (hB p (mem_univ p)).trans (le_max_left _ _)
  obtain ⟨δ₀,hδ₀,hsmall⟩ := SmoothPulseEstimate.endpoint_close m hν hM he
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hδ₀ hT)
  have hδ₀' := hδ'.trans_le (min_le_left _ _)
  have hδT := hδ'.trans_le (min_le_right _ _)
  obtain ⟨y,⟨w,c,_,hcd,hcs,hcf⟩,hy⟩ := ha ν n (by unfold n; omega) hν v z hv hz hzv
    (T - δ) (ε/3) (sub_pos.mpr hδT) he
  let a := w.state (T-δ)
  have hsol : a ∈ solenoidalFields := w.state_divergence _
  have haM : ‖realize n a‖ ≤ M := by
    change ‖realize n (w.state (T-δ))‖ ≤ M
    rw [w.terminal]
    apply le_trans _ (le_max_right _ _)
    have hn := norm_le_norm_sub_add y (realize n z)
    linarith
  have haz : ‖realize r a - realize r z‖ < ε/3 :=
    (SmoothGluing.lowerToState_error_le hrn w z).trans_lt hy
  let D := ConstructedSmoothEvolution.smoothForce ν hν
  let Y := fun p => D.curve a (SmoothPulseEstimate.family (F p) δ) δ
  have hcont : Continuous (fun p => realize m (Y p)) :=
    SmoothPulseContinuity.continuous_endpoint m hm4 g hν hδ (fun _ => a)
      (fun _ => hsol) continuous_const b b.continuous
  have hlow : Continuous (fun p => realize r (Y p)) := by
    simpa only [Function.comp_def,lowerNat_realize] using
      (lowerNat r m hrm).continuous.comp hcont
  refine ⟨⟨_,hlow⟩,?_,?_⟩
  · intro p
    obtain ⟨u,hdf⟩ :=
      SmoothPulseEstimate.exists_trajectory r g hν hδ a hsol (b p)
    exact SmoothGluing.append_of_eq (SmoothGluing.lowerToState hrn w) u
      (sub_add_cancel T δ) hcd hcs hcf (SmoothPulseEstimate.coeff_contDiff _ _)
      (SmoothPulseEstimate.coeff_tsupport hδ _) hdf
  · intro p
    have hp : ‖realize m (Y p) - (realize m a + realize m (F p))‖ < ε/3 :=
      hsmall δ hδ hδ₀' a (F p) hsol (hF p) haM (hFM p)
    rw [← map_add] at hp
    have hp' := (norm_realize_sub_le r m hrm (Y p) (a + F p)).trans_lt hp
    rw [map_add] at hp'
    change ‖realize r (Y p) - (x + increment r g (b p))‖ < ε
    rw [increment_apply]
    have h₁ := dist_triangle (realize r (Y p)) (realize r a + realize r (F p))
      (x + realize r (F p))
    simp only [dist_eq_norm] at h₁
    rw [add_sub_add_right_eq_sub] at h₁
    have h₂ := dist_triangle (realize r a) (realize r z) x
    simp only [dist_eq_norm] at h₂
    change ‖realize r (Y p) - (x + realize r (F p))‖ < ε
    linarith

end ControlFoundations.PulseFamilies
