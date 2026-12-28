module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedReach
public import ControlFoundations.ForcedSpace
public import ControlFoundations.ForcedAmplitude
public import ControlFoundations.ForcedStability
public import ControlFoundations.ForceCost
public import ControlFoundations.SmoothPulseEstimate
public import ControlFoundations.EnergyConvergence
public import ControlFoundations.SmoothReference

/-!
# Smooth direct shifts in the presence of the prescribed force

One finite set of smooth centres covers the incoming family in Hᵐ.
The ideal pulse solutions have uniformly bounded Hᵐ⁺³ norms, once the
duration is small enough. The force error is the prescribed background
alone. Its L² Hᵐ⁻¹ cost on a sufficiently short interval is uniformly small
for the whole sequence of approximants and every location of the interval.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForcedPulse

open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open Registry PhysicalObservations PhysicalForcedReference PhysicalActuatorCoefficients
open ForcedEvolution ForcedReach SmoothPulseEstimate EnergyApproximation
open CanonicalLinearizedProjection (Family)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

variable {m : ℕ} {ν T δ a : ℝ} {f : ℝ → L2} {K : Type*}
  [TopologicalSpace K] [CompactSpace K]

/-- Finitely many smooth centres suffice at any fixed accuracy. -/
theorem centres (U : C(K,phase m)) (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ M ≥ 0, ∀ p : K, ∃ v ∈ solenoidalFields,
      dist (U p).val (realize m v) < σ ∧ ‖realize n v‖ ≤ M := by
  let A := fun v : solenoidalFields => {p : K | dist (U p).val (realize m v.val) < σ}
  have ho : ∀ v, IsOpen (A v) := fun _ => isOpen_lt
    ((continuous_subtype_val.comp U.continuous).dist continuous_const) continuous_const
  have ha : univ ⊆ ⋃ v, A v := by
    intro p _
    have hp : (U p).val ∈ closure (smoothStates m : Set (Sobolev (m : ℝ))) := (U p).property
    obtain ⟨z,hz,hpz⟩ := Metric.mem_closure_iff.mp hp σ hσ
    obtain ⟨v,hv,rfl⟩ := (mem_smoothStates_iff m _).mp hz
    exact mem_iUnion_of_mem (⟨v,hv⟩ : solenoidalFields) hpz
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover A ho ha
  obtain ⟨M,hM⟩ := (s.finite_toSet.image (fun v => ‖realize n v.val‖)).bddAbove
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro p
  obtain ⟨v,hv⟩ := mem_iUnion.mp (hs (mem_univ p))
  obtain ⟨hvs,hvp⟩ := mem_iUnion.mp hv
  exact ⟨v.val,v.property,hvp,(hM (mem_image_of_mem _ hvs)).trans (le_max_right _ _)⟩

open ReturnClock HigherEnergyEvolution PhysicalPulseBounds in
/-- For a smooth incoming centre and a smooth shift, the product of
duration and the high norm of the pulse is bounded by one. -/
theorem ideal (m : ℕ) (hm : 1 ≤ m) (hν : 0 < ν) {M ε : ℝ} (hM : 0 ≤ M)
    (hε : 0 < ε) :
    ∃ η > 0, ∀ δ : ℝ, 0 < δ → δ < η →
      ∀ v w : SmoothField, v ∈ solenoidalFields → w ∈ solenoidalFields →
      ‖realize (m+4) v‖ ≤ M → ‖realize (m+4) w‖ ≤ M →
      ∃ R : Reference ν δ, R.force = family w δ ∧ R.state 0 = v ∧
        dist (realize m (R.state δ)) (realize m v + realize m w) < ε ∧
        ∃ L ≥ 0, L * δ ≤ 1 ∧ ∀ t ∈ Icc 0 δ, ‖realize (m+3) (R.state t)‖ ≤ L := by
  obtain ⟨J,hJ⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    injectionPulse_contDiff.continuous.continuousOn
  obtain ⟨s,hs,he⟩ := endpoint_close m hν hM hε
  let L := uniformHighBound (m+4) 0 (J*M) M
  have hL : 0 ≤ L := uniformHighBound_nonneg _ _ _ _
  let d := smallParameterThreshold (m+4) 0 (J*M) M
  have hd : 0 < d := smallParameterThreshold_pos _ _ _ _
  refine ⟨min s (min d (1/(L+1))),lt_min hs (lt_min hd (by positivity)),?_⟩
  intro δ hδ hδ' v w hv hw hvM hwM
  obtain ⟨hδs,hδd,hδL⟩ := (show δ < s ∧ δ < d ∧ δ < 1/(L+1) by
    simpa only [lt_min_iff] using hδ')
  let D := ConstructedSmoothEvolution.smoothForce ν hν
  refine ⟨D.reference v hv (family w δ) δ,rfl,D.reference_initial _ _ _ _,?_,L,hL,?_,?_⟩
  · rw [dist_eq_norm]
    exact he δ hδ hδs v w hv hw hvM hwM
  · exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans
      ((lt_div_iff₀' (by positivity : 0 < L+1)).mp hδL).le
  intro t ht
  have ht' : t/δ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hδ.le,(div_le_one hδ).mpr ht.2⟩
  have hh := high_bound (m+4) (by omega) D hν.le hδ hM hJ hδd.le v w hv hw hvM hwM _ ht'
  rw [mul_div_cancel₀ _ hδ.ne'] at hh
  exact (SobolevScale.norm_ofSmoothVector_mono (show m+3 ≤ m+4 by omega)
    (SobolevLens.ofPeriodicPlanar (D.curve v (family w δ) t) (smooth _) (periodic _))).trans hh

/-- Changing the force by a fixed smooth compactly supported control
commutes with taking the strong limit of smooth-force solutions. -/
theorem controlled_limit {s : ℝ} (hν : 0 < ν) (hδ : 0 < s-a)
    (g : Fin 2 → SmoothField) (c : ℝ → Fin 2 → ℝ)
    (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hs : tsupport c ⊆ Ioo 0 (s-a))
    (H : Family) (hH : ∀ t, field H t = ∑ i, c t i • g i)
    (F : ℕ → Family)
    (hf : MemLp (fun t => f (a+t)) 2 (volume.restrict (Icc 0 (s-a))))
    (hF : Tendsto (fun n => ∫ t in Icc 0 (s-a),
      ‖physical (field (F n) t) - f (a+t)‖ ^ 2) atTop (𝓝 0))
    (u : ℕ → Reference (ν/period^2) (s-a)) {x y : Sobolev (m : ℝ)}
    (hu : ∀ n t, field (u n).force t = field (F n) t + field H t)
    (hx : Tendsto (fun n => realize m ((u n).state 0)) atTop (𝓝 x))
    (hy : Tendsto (fun n => realize m ((u n).state (s-a))) atTop (𝓝 y)) :
    Reach (fun i => representativeField (g i)) ν f a s (realization m x) (realization m y) := by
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
  have heq : f' = totalForce (fun t => f (a+t)) G (fun i t => c t i) := by
    funext t
    rw [show f' t = f (a+t) + physical (field H t) from rfl,hH,← realization_realize m]
    simp only [map_sum,map_smul,realization_realize,totalForce,forcing,G,toL2_representativeField]
  rw [heq] at hv
  exact ⟨_,SmoothObservables.admissible hc hs,v,hv,
    tendsto_nhds_unique (hconv.tendsto_at (right_mem_Icc.mpr hδ.le)) hy'⟩

/-- A perturbation of a direct pulse may vary in the approximation
index. The uniform bound uses only its integrated Hᵐ⁻¹ cost. -/
theorem perturbed (hm : 1 ≤ m) (hν : 0 < ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ > 0, σ ≤ ε/4 ∧ ∀ M ≥ 0, ∃ η > 0, ∀ δ : ℝ, 0 < δ → δ < η →
      ∀ v w : SmoothField, v ∈ solenoidalFields → w ∈ solenoidalFields →
      ‖realize (m+4) v‖ ≤ M → ‖realize (m+4) w‖ ≤ M →
      ∀ (F : ℕ → Family) (u : ℕ → Reference ν δ) (x y : Sobolev (m : ℝ)),
      dist x (realize m v) < σ →
      (∀ n t, field (u n).force t = field (F n) t + field (family w δ) t) →
      (∀ n, (∫ t in Icc 0 δ, ‖realize (m-1) (field (F n) t)‖ ^ 2) < σ) →
      Tendsto (fun n => realize m ((u n).state 0)) atTop (𝓝 x) →
      Tendsto (fun n => realize m ((u n).state δ)) atTop (𝓝 y) →
      dist y (realize m v + realize m w) < ε/2 := by
  have he : 0 < ε/4 := by positivity
  obtain ⟨σ,hσ,hstable⟩ := ForcedStability.stable m hm hν (B := 1) (τ := 1) he
  refine ⟨min σ (ε/4),lt_min hσ he,min_le_right _ _,?_⟩
  intro M hM
  obtain ⟨η,hη,hideal⟩ := ideal m hm hν hM he
  refine ⟨min η 1,lt_min hη zero_lt_one,?_⟩
  intro δ hδ hδ' v w hv hw hvM hwM F u x y hxv hu hF hx hy
  obtain ⟨R,hR,hi,hclose,L,hL,ht,hb⟩ :=
    hideal δ hδ (hδ'.trans_le (min_le_left _ _)) v w hv hw hvM hwM
  have h : dist y (realize m (R.state δ)) ≤ ε/4 := by
    apply le_of_tendsto (hy.dist tendsto_const_nhds)
    filter_upwards [(hx.dist tendsto_const_nhds).eventually
      (gt_mem_nhds (hxv.trans_le (min_le_left _ _)))] with n hn
    rw [dist_eq_norm]
    refine (hstable hδ (hδ'.le.trans (min_le_right _ _)) hL ht (u n) R hb ?_ ?_).le
    · rw [hi,← dist_eq_norm]
      exact hn
    · simpa only [ReferenceStability.forceError,hR,hu,add_sub_cancel_right] using
        (hF n).trans_le (min_le_left _ _)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt h hclose).trans_eq (by ring))

private theorem pulse_sum (g : Fin 2 → SmoothField) (b : Fin 2 → ℝ) (δ t : ℝ) :
    ∑ i, b i • field (family (g i) δ) t = field (family (∑ i, b i • g i) δ) t := by
  simp only [field_family,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ => smul_comm _ _ _)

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
  refine ⟨Y,⟨has.le,?_⟩,(ContinuousMap.dist_lt_iff hε).mpr ?_⟩
  · intro p
    obtain ⟨u,hu,hx,hy⟩ := hu p
    exact controlled_limit hν hδ g _ (coeff_contDiff δ (b p)) (coeff_tsupport hδ (b p))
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

end ControlFoundations.ForcedPulse
