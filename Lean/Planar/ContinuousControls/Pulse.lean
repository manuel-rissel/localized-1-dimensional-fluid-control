module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.ContinuousControls.Reach
public import ControlFoundations.ForcedPulse

/-! # Direct periodic shifts with continuous choices of signals

Adapted from ControlFoundations.ForcedPulse (Apache-2.0). The energy limit
retains the specified time coefficients. Each coefficient is a fixed
rescaled smooth pulse multiplied by the corresponding coordinate of
the continuous amplitude map, so every time derivative varies jointly
continuously in the parameter and time.
-/

@[expose] public noncomputable section
namespace Planar.ContinuousControls

open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open ControlFoundations ControlFoundations.Registry PhysicalObservations PhysicalForcedReference
open PhysicalActuatorCoefficients ForcedEvolution SmoothPulseEstimate EnergyApproximation
open ForcedReach (FreeEndpoint)
open ForcedPulse (centres perturbed)
open CanonicalLinearizedProjection (Family)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

variable {m : ℕ} {ν T δ a : ℝ} {f : ℝ → L2} {K : Type*}
  [TopologicalSpace K] [CompactSpace K]

omit [CompactSpace K] in
theorem coeff_continuous (δ : ℝ) (b : C(K,Fin 2 → ℝ)) (i : Fin 2) (n : ℕ) :
    Continuous (fun z : K × ℝ =>
      iteratedDeriv n (fun t => SmoothPulseEstimate.coeff δ (b z.1) t i) z.2) := by
  simp only [SmoothPulseEstimate.coeff,Pi.smul_apply,smul_eq_mul,iteratedDeriv_mul_const_field]
  exact (((scalar_contDiff δ).continuous_iteratedDeriv n (by simp)).comp continuous_snd).mul
    (((continuous_apply i).comp b.continuous).comp continuous_fst)

/-- The approximation of the background force converges with exactly
the prescribed coefficients on the physical profiles. -/
theorem controlled_limit {s : ℝ} (hν : 0 < ν) (hδ : 0 < s-a)
    (g : Fin 2 → SmoothField) (c : ℝ → Fin 2 → ℝ)
    (H : Family) (hH : ∀ t, field H t = ∑ i, c t i • g i)
    (F : ℕ → Family)
    (hf : MemLp (fun t => f (a+t)) 2 (volume.restrict (Icc 0 (s-a))))
    (hF : Tendsto (fun n => ∫ t in Icc 0 (s-a),
      ‖physical (field (F n) t) - f (a+t)‖ ^ 2) atTop (𝓝 0))
    (u : ℕ → Reference (ν/period^2) (s-a)) {x y : Sobolev (m : ℝ)}
    (hu : ∀ n t, field (u n).force t = field (F n) t + field H t)
    (hx : Tendsto (fun n => realize m ((u n).state 0)) atTop (𝓝 x))
    (hy : Tendsto (fun n => realize m ((u n).state (s-a))) atTop (𝓝 y)) :
    ∃ v, Solution ν (s-a) (realization m x)
      (FiniteControls.total (fun t => f (a+t)) (fun i => representativeField (g i))
        (fun i t => c t i)) v ∧ v (s-a) = realization m y := by
  let G i := representativeField (g i)
  let f' t := f (a+t) + physical (field H t)
  have hfi : MemLp f' 2 (volume.restrict (Icc 0 (s-a))) := hf.add (memLp_family _ H)
  have hlim : Tendsto (fun n => ∫ t in Icc 0 (s-a), ‖drive (u n) t - f' t‖ ^ 2)
      atTop (𝓝 0) := by
    simpa only [drive,hu,physical_add,f',add_sub_add_right_eq_sub] using hF
  have hx' : Tendsto (fun n => velocity (u n) 0) atTop (𝓝 (realization m x)) := by
    simpa only [Function.comp_def,realization_realize,velocity] using
      ((realization m).continuous.tendsto _).comp hx
  have hy' : Tendsto (fun n => velocity (u n) (s-a)) atTop (𝓝 (realization m y)) := by
    simpa only [Function.comp_def,realization_realize,velocity] using
      ((realization m).continuous.tendsto _).comp hy
  obtain ⟨v,hv,hconv,_⟩ := convergence hν hδ u hx' hfi hlim
    (fun n => SmoothReference.solution hν hδ (u n))
  have heq : f' = FiniteControls.total (fun t => f (a+t)) G (fun i t => c t i) := by
    funext t
    rw [show f' t = f (a+t) + physical (field H t) from rfl,hH,← realization_realize m]
    simp only [map_sum,map_smul,realization_realize,FiniteControls.total,G,toL2_representativeField]
  rw [heq] at hv
  exact ⟨v,hv,
    tendsto_nhds_unique (hconv.tendsto_at (right_mem_Icc.mpr hδ.le)) hy'⟩

private theorem pulse_sum (g : Fin 2 → SmoothField) (b : Fin 2 → ℝ) (δ t : ℝ) :
    ∑ i, b i • field (family (g i) δ) t = field (family (∑ i, b i • g i) δ) t := by
  simp only [field_family,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ => smul_comm _ _ _)

omit [CompactSpace K] [TopologicalSpace K] in
theorem pulse_support (hδ : 0 < δ) (b : K → Fin 2 → ℝ) :
    CommonSupport δ (fun p i t => SmoothPulseEstimate.coeff δ (b p) t i) := by
  let c := SmoothPulseEstimate.coeff δ (fun _ => 1)
  have hs : tsupport c ⊆ Ioo 0 δ := coeff_tsupport hδ _
  refine ⟨tsupport c,isCompact_Icc.of_isClosed_subset (isClosed_tsupport c)
    (hs.trans Ioo_subset_Icc_self),hs,?_⟩
  intro p i
  apply closure_mono
  intro t ht
  change c t ≠ 0
  intro he
  have h := congrFun he i
  simp only [c,SmoothPulseEstimate.coeff,Pi.smul_apply,smul_eq_mul,mul_one,Pi.zero_apply] at h
  apply ht
  simp [SmoothPulseEstimate.coeff,h]

/-- A single duration threshold works for every nearby incoming family
and for every position of the pulse within the prescribed interval. -/
theorem direct (hm : 1 ≤ m) (hν : 0 < ν) (hf : ∃ F, ForceCost.Approx m T f F)
    (he : FreeEndpoint m ν T f)
    (g : Fin 2 → SmoothField) (hg : ∀ i, g i ∈ solenoidalFields)
    (U : C(K,phase m)) (b : C(K,Fin 2 → ℝ)) (V : C(K,phase m))
    (hV : ∀ p, (V p).val = (U p).val + synthesis m g (b p)) :
    (evolution K (fun i => representativeField (g i)) m ν T f he).Relates U V := by
  intro ε hε
  have hν' := div_pos hν (sq_pos_of_pos period_pos)
  obtain ⟨F,hF⟩ := hf
  have hC := hF.cauchy
  obtain ⟨σ,hσ,hσε,hbound⟩ := perturbed hm hν' hε
  obtain ⟨d,hd,hcost⟩ := ForceDensity.uniform_short (m := m-1) (F := F) hC σ hσ
  obtain ⟨M,hM,hcover⟩ := centres U (m+4) (half_pos hσ)
  have hc : Continuous (fun p => synthesis (m+4) g (b p)) :=
    (synthesis (m+4) g).toContinuousLinearMap.continuous.comp b.continuous
  obtain ⟨N,hN⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨η,hη,hcompare⟩ := hbound (max M N) (hM.trans (le_max_left _ _))
  refine ⟨min (min d η) (σ/2),lt_min (lt_min hd hη) (half_pos hσ),?_⟩
  intro a s ha hs has hlen X hX
  let δ := s-a
  have hδ : 0 < δ := sub_pos.mpr has
  have hs' : a+δ ≤ T := by unfold δ; rwa [add_sub_cancel]
  have hlen' := hlen.trans_le (min_le_left _ _)
  let F' := fun n => ForceCost.shift a (F n)
  have hF' := hF.shifted ha hδ.le hs'
  obtain ⟨Y,hY⟩ := amplitude_endpoint hm hν' hδ F' hF'.cauchy X b (fun i => family (g i) δ)
  let w := fun p => ∑ i, b p i • g i
  have hu : ∀ p, ∃ u : ℕ → Reference (ν/period^2) δ,
      (∀ n t, field (u n).force t = field (F' n) t + field (family (w p) δ) t) ∧
      Tendsto (fun n => realize m ((u n).state 0)) atTop (𝓝 (X p).val) ∧
      Tendsto (fun n => realize m ((u n).state δ)) atTop (𝓝 (Y p).val) := by
    intro p
    obtain ⟨u,hu,hx,hy⟩ := hY p
    exact ⟨u,fun n t => (hu n t).trans (congrArg (_ + ·) (pulse_sum g (b p) δ t)),hx,hy⟩
  have hw (n : ℕ) (p : K) : realize n (w p) = synthesis n g (b p) := by
    simp only [w,map_sum,map_smul,synthesis_apply]
  refine ⟨Y,⟨has.le,fun p i t => SmoothPulseEstimate.coeff δ (b p) t i,
    fun p => SmoothObservables.admissible (coeff_contDiff δ (b p)) (coeff_tsupport hδ (b p)),
    pulse_support hδ b,coeff_continuous δ b,?_⟩,(ContinuousMap.dist_lt_iff hε).mpr ?_⟩
  · intro p
    obtain ⟨u,hu,hx,hy⟩ := hu p
    exact controlled_limit hν hδ g (SmoothPulseEstimate.coeff δ (b p))
      (family (w p) δ) (pulse_eq g δ (b p)) F' hF'.memLp hF'.energy u hu hx hy
  intro p
  obtain ⟨u,hu,hx,hy⟩ := hu p
  obtain ⟨v,hv,hpv,hvM⟩ := hcover p
  have hw' : w p ∈ solenoidalFields :=
    solenoidalFields.sum_mem (fun i _ => solenoidalFields.smul_mem _ (hg i))
  have hv' : dist (X p).val (realize m v) < σ := by
    have hp := ((ContinuousMap.dist_apply_le_dist p).trans_lt hX).trans_le (min_le_right _ _)
    exact (dist_triangle _ (U p).val _).trans_lt ((add_lt_add hp hpv).trans_eq (add_halves _))
  have hcost' (n : ℕ) : (∫ t in Icc 0 δ, ‖realize (m-1) (field (F' n) t)‖ ^ 2) < σ := by
    unfold F'
    simp only [ForceCost.field_shift]
    rw [ForceCost.shift_integral (fun t => ‖realize (m-1) (field (F n) t)‖ ^ 2) a hδ.le,
      show a+δ = s by unfold δ; ring]
    exact hcost n a s ha hs has.le (hlen'.trans_le (min_le_left _ _))
  have hnear := hcompare δ hδ (hlen'.trans_le (min_le_right _ _)) v (w p) hv hw'
    (hvM.trans (le_max_left _ _))
    (by rw [hw]; exact (hN p (mem_univ p)).trans (le_max_right _ _))
    F' u (X p).val (Y p).val hv' hu hcost' hx hy
  rw [Subtype.dist_eq,hV,← hw]
  refine (dist_triangle _ (realize m v + realize m (w p)) _).trans_lt ?_
  rw [dist_add_right,dist_comm (realize m v)]
  linarith

/-- Zero amplitude gives approximate identity on all short intervals. -/
theorem idle (hm : 1 ≤ m) (hν : 0 < ν) (hf : ∃ F, ForceCost.Approx m T f F)
    (he : FreeEndpoint m ν T f) (g : Fin 2 → SmoothField)
    (hg : ∀ i, g i ∈ solenoidalFields) (U : C(K,phase m)) :
    (evolution K (fun i => representativeField (g i)) m ν T f he).Relates U U := by
  apply direct hm hν hf he g hg U 0
  intro p
  change (U p).val = (U p).val + synthesis m g 0
  rw [map_zero,add_zero]

/-- Every fixed direction in the actuator span is available with
arbitrary continuous scalar amplitude. -/
theorem available_span (hm : 1 ≤ m) (hν : 0 < ν) (hf : ∃ F, ForceCost.Approx m T f F)
    (he : FreeEndpoint m ν T f) (g : Fin 2 → SmoothField)
    (hg : ∀ i, g i ∈ solenoidalFields) (d : strong m) (hd : d.val ∈ realizedSpan m g) :
    ForcedSpace.Available (evolution K (fun i => representativeField (g i)) m ν T f he) d := by
  obtain ⟨b,hb⟩ := hd
  intro U a
  apply direct hm hν hf he g hg U (a • ContinuousMap.const K b)
  intro p
  change (U p).val + a p • d.val = (U p).val + synthesis m g (a p • b)
  rw [map_smul,hb]

end Planar.ContinuousControls
