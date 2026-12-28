module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.TimeStability

/-!
# Continuous families of endpoints for two physical controls

The uniform perturbation radius below depends on a common upper bound
for the high order reference solutions. Neither the incoming velocities
nor the time coefficients have to agree. At a fixed initial state this
gives a continuous path through the endpoints of any two smooth controls.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScaleContinuity

open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalStress
open PhysicalActuatorCoefficients PhysicalControlWords PhysicalSobolevLowering
open DerivativeEnergyNorm PhysicalDifferenceEnergy HigherEnergyEvolution
open PhysicalPhaseSpace
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

/-- The error at time zero can be carried separately along the
homogeneous equation throughout the first crossing argument. -/
theorem below_with_initial (S : Finset ℝ) {f G : ℝ → ℝ} {T C δ : ℝ} (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hδ : δ ≤ 1/2) (hf : Continuous f) (hf₀ : 0 ≤ f 0)
    (hi : IntegrableOn G (Icc 0 T)) (hn : ∀ t, 0 ≤ G t)
    (hc : ∀ t ∈ Ioo 0 T, t ∉ S → ContinuousAt G t)
    (hd : ∀ t ∈ Ioo 0 T, t ∉ S → f t ≤ 1 →
      ∃ r, HasDerivAt f r t ∧ r ≤ C * f t + G t)
    (hsmall : Real.exp (C*T) * (f 0 + ∫ t in Icc 0 T, G t) < δ) : f T < δ := by
  let p : ℝ → ℝ := fun t => f 0 * Real.exp (C*t)
  have hp : Continuous p := by unfold p; fun_prop
  let F := fun t => 2 * (f t - p t)
  have hF : Continuous F := continuous_const.mul (hf.sub hp)
  have hp₀ : F 0 = 0 := by simp [F,p]
  have hpT : 0 ≤ p T := mul_nonneg hf₀ (Real.exp_pos _).le
  have hpT' : p T ≤ 1/2 := by
    have h := mul_nonneg (Real.exp_pos (C*T)).le
      (show 0 ≤ ∫ t in Icc 0 T, G t from integral_nonneg hn)
    unfold p
    linarith
  have hx : Real.exp (C*T) * (∫ t in Icc 0 T, 2 * G t) < 2 * (δ - p T) := by
    rw [integral_const_mul]
    unfold p
    linarith
  have he : F T < 2 * (δ - p T) := by
    refine TimeEstimate.below S hT hC (by linarith) hF hp₀ (hi.const_mul 2)
      (fun t => mul_nonneg (by norm_num) (hn t))
      (fun t ht hs => continuousAt_const.mul (hc t ht hs)) ?_ hx
    intro t ht hs hdiff
    have hpt : p t ≤ p T := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hC)) hf₀
    unfold F at hdiff
    have hft : f t ≤ 1 := by linarith
    obtain ⟨r,hr,hr'⟩ := hd t ht hs hft
    have hpd : HasDerivAt p (C * p t) t := by
      convert (((hasDerivAt_id t).const_mul C).exp).const_mul (f 0) using 1 <;> dsimp [p]
      ring
    refine ⟨_,(hr.fun_sub hpd).const_mul 2,?_⟩
    unfold F
    linarith
  unfold F at he
  linarith

set_option maxHeartbeats 1000000 in
/-- A uniform perturbation radius at all high order reference solutions
bounded by M on intervals of length at most τ. The coefficient discrepancy is
measured by its squared L² norm. -/
theorem stable_uniform (m : ℕ) (hm : 4 ≤ m) (g : Fin 2 → SmoothField)
    {ν τ : ℝ} (hν : 0 < ν) (_hτ : 0 < τ)
    {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ {T : ℝ}, 0 < T → T ≤ τ → ∀ {x y : Sobolev (m : ℝ)} {X Y : Sobolev ((m+3:ℕ) : ℝ)}
      (u : Trajectory m ν (physicalSpan g) T x y)
      (v : Trajectory (m+3) ν (physicalSpan g) T X Y)
      (d c : ℝ → Fin 2 → ℝ), IsAdmissible T u.switches d →
      IsAdmissible T v.switches c →
      (∀ t, u.force t = ∑ i, d t i • g i) →
      (∀ t, v.force t = ∑ i, c t i • g i) →
      (∀ t ∈ Icc 0 T, ‖realize (m+3) (v.state t)‖ ≤ M) →
      ‖x - lowerNat m (m+3) (by omega) X‖ < ρ →
      IntegrableOn (fun t => ‖d t - c t‖ ^ 2) (Icc 0 T) →
      (∫ t in Icc 0 T, ‖d t - c t‖ ^ 2) < ρ →
      ‖y - lowerNat m (m+3) (by omega) Y‖ < ε := by
  let C := 2 * stabilityRate m M 1 + 1
  have hC : 0 ≤ C := by
    have := stabilityRate_nonneg m hM zero_le_one
    unfold C
    positivity
  let A : (Fin 2 → ℝ) →L[ℝ] Sobolev (m : ℝ) := (synthesis m g).toContinuousLinearMap
  let B := (forcingCoefficient m 1)^2 * ‖A‖^2 + 1
  have hB : 0 < B := by unfold B; positivity
  let δ := min (ε^2) (1/2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  let radius := fun q : ℝ => Real.exp (C*τ) * ((comparisonConstant m * q)^2 + B * q)
  have hr : Continuous radius := by unfold radius; fun_prop
  have hzero : radius 0 < δ := by simpa [radius] using hδ
  have hnear : ∀ᶠ q : ℝ in 𝓝[>] 0, radius q < δ :=
    nhdsWithin_le_nhds (hr.continuousAt.eventually (Iio_mem_nhds hzero))
  obtain ⟨ρ,hρ,hrho⟩ := (eventually_mem_nhdsWithin.and hnear).exists
  refine ⟨ρ,hρ,?_⟩
  intro T hT hτ x y X Y u v d c hd hc hu hv hb hx hi hsmall
  let w := trajectory (Nat.le_add_right m 3) v
  let F := fun t => energyNorm m (realize m (u.state t - v.state t)) ^ 2
  have hF : Continuous F := by
    have hvc : Continuous (fun t => realize m (v.state t)) := w.state_continuous
    unfold F
    simp only [map_sub]
    exact ((energyNorm_continuous m).comp (u.state_continuous.sub hvc)).pow 2
  have hF₀ : F 0 ≤ (comparisonConstant m * ρ)^2 := by
    have hw : realize m (v.state 0) = lowerNat m (m+3) (by omega) X := by
      exact w.initial
    unfold F
    rw [map_sub,u.initial,hw]
    exact pow_le_pow_left₀ (energyNorm_nonneg m _) ((energyNorm_le _ _).trans
      (mul_le_mul_of_nonneg_left hx.le (comparisonConstant_nonneg _))) 2
  let G := fun t => B * ‖d t - c t‖ ^ 2
  let S := u.switches ∪ v.switches
  have hG : ∀ t ∈ Ioo 0 T, t ∉ S → ContinuousAt G t := by
    intro t _ ht
    have hct := hc.2.2.1 t (fun h => ht (Finset.mem_union_right _ h))
    have hdt := hd.2.2.1 t (fun h => ht (Finset.mem_union_left _ h))
    exact continuousAt_const.mul ((hdt.sub hct).norm.pow 2)
  have hforce : ∀ t, (forcingCoefficient m 1)^2 * ‖realize m (u.force t - v.force t)‖^2
      ≤ G t := by
    intro t
    have he : realize m (u.force t - v.force t) = A (d t - c t) := by
      rw [hu,hv,map_sub,map_sub]
      simp only [map_sum, map_smul]
      rfl
    rw [he]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (A.le_opNorm (d t - c t)) 2) (sq_nonneg (forcingCoefficient m 1))
    rw [mul_pow, ← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))
  have hsmall' : Real.exp (C*T) * (F 0 + ∫ t in Icc 0 T, G t) < δ := by
    unfold G
    rw [integral_const_mul]
    have hp : 0 < ρ := hρ
    refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (add_le_add hF₀
      (mul_le_mul_of_nonneg_left hsmall.le hB.le)) (Real.exp_pos (C*T)).le).trans ?_) hrho
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ hC)) (by positivity)
  have ht : F T < δ := by
    refine below_with_initial S hT.le hC (min_le_right _ _) hF (sq_nonneg _) (hi.const_mul B)
      (fun t => mul_nonneg hB.le (sq_nonneg _)) hG ?_ hsmall'
    intro t ht hs' hdiff
    have hle := norm_realize_le_energyNorm m (u.state t - v.state t)
    have hdiff' : ‖realize m (u.state t - v.state t)‖ ≤ 1 := by
      unfold F at hdiff
      nlinarith
    obtain ⟨r,hr,hbound⟩ := TimePairing.derivative_bound m hm hν.le
      u.state v.state u.force v.force hM (u.state_divergence t) (v.state_divergence t)
      (u.equation t ht (fun h => hs' (Finset.mem_union_left _ h)))
      (w.equation t ht (fun h => hs' (Finset.mem_union_right _ h)))
      (hb t (Ioo_subset_Icc_self ht)) hdiff'
    exact ⟨r,hr,hbound.trans (add_le_add le_rfl (hforce t))⟩
  have hend : energyNorm m (realize m (u.state T - v.state T)) ^ 2 < ε ^ 2 :=
    ht.trans_le (min_le_left _ _)
  rw [← u.terminal,← v.terminal,lowerNat_realize,← map_sub]
  exact lt_of_le_of_lt (norm_realize_le_energyNorm _ _) (by nlinarith)

theorem admissible {T : ℝ} (S : Finset ℝ) {d : ℝ → Fin 2 → ℝ}
    (hd : Continuous d) (hs : tsupport d ⊆ Ioo 0 T) : IsAdmissible T S d := by
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_bound_of_continuousOn
    hd.continuousOn
  have hb : ∀ t i, |d t i| ≤ max B 0 := by
    intro t i
    by_cases ht : t ∈ Icc 0 T
    · rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ i).trans ((hB t ht).trans (le_max_left _ _))
    · have hz : d t = 0 := by
        by_contra h
        exact ht (Ioo_subset_Icc_self (hs (subset_tsupport d h)))
      simp [hz]
  refine ⟨hd.stronglyMeasurable,⟨max B 0, le_max_right _ _, hb⟩,fun _ _ => hd.continuousAt, ?_⟩
  intro i
  apply memLp_top_of_bound ((continuous_apply i).comp hd).aestronglyMeasurable (max B 0)
  exact Eventually.of_forall (fun t => by simpa using hb t i)

set_option maxHeartbeats 600000 in
/-- Stability at a single trajectory of order m for smooth controls.
A second solution at order m+3 serves as a common comparison for every
nearby input, including the reference trajectory itself. -/
theorem stable_at (m : ℕ) (hm : 4 ≤ m) (g : Fin 2 → SmoothField)
    {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {x y : Sobolev (m : ℝ)} (u : Trajectory m ν (physicalSpan g) T x y)
    (c : ℝ → Fin 2 → ℝ) (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hs : tsupport c ⊆ Ioo 0 T)
    (hu : ∀ t, u.force t = ∑ i, c t i • g i) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ {x' y' : Sobolev (m : ℝ)}
      (w : Trajectory m ν (physicalSpan g) T x' y')
      (d : ℝ → Fin 2 → ℝ), IsAdmissible T w.switches d →
      (∀ t, w.force t = ∑ i, d t i • g i) →
      ‖x' - x‖ < ρ →
      IntegrableOn (fun t => ‖d t - c t‖ ^ 2) (Icc 0 T) →
      (∫ t in Icc 0 T, ‖d t - c t‖ ^ 2) < ρ →
      ‖y' - y‖ < ε := by
  obtain ⟨Y,v,hv⟩ := SmoothTrajectory.exists_trajectory (m+3) g hν hT (u.state 0)
    (u.state_divergence 0) c hc hs
  obtain ⟨M,hb⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_bound_of_continuousOn
    v.state_continuous.continuousOn
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 ⟨le_rfl,hT.le⟩)
  obtain ⟨ρ,hρ,hbnd⟩ := stable_uniform m hm g hν hT hM (half_pos hε)
  have ha := admissible v.switches hc.continuous hs
  have h₁ := hbnd hT le_rfl u v c c (admissible _ hc.continuous hs) ha hu hv hb
    (by simpa only [lowerNat_realize,u.initial,sub_self,norm_zero] using hρ)
    (by simp) (by simpa using hρ)
  refine ⟨ρ,hρ,?_⟩
  intro x' y' w d hd hw hx hi he
  have h₂ := hbnd hT le_rfl w v d c hd ha hw hv hb (by rwa [lowerNat_realize,u.initial]) hi he
  let z := lowerNat m (m+3) (by omega) Y
  calc
    ‖y' - y‖ ≤ ‖y' - z‖ + ‖y - z‖ := by
      simpa only [dist_eq_norm] using dist_triangle_right y' y z
    _ < ε/2 + ε/2 := add_lt_add h₂ h₁
    _ = ε := add_halves ε

/-- At a smooth control, the endpoint is independent of the
choice of physical trajectory. -/
theorem terminal_unique (m : ℕ) (hm : 4 ≤ m) (g : Fin 2 → SmoothField)
    {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {x y z : Sobolev (m : ℝ)} (u : Trajectory m ν (physicalSpan g) T x y)
    (v : Trajectory m ν (physicalSpan g) T x z)
    (c : ℝ → Fin 2 → ℝ) (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hs : tsupport c ⊆ Ioo 0 T)
    (hu : ∀ t, u.force t = ∑ i, c t i • g i)
    (hv : ∀ t, v.force t = ∑ i, c t i • g i) : y = z := by
  by_contra h
  have hpos : 0 < ‖z-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
  obtain ⟨ρ,hρ,hb⟩ := stable_at m hm g hν hT u c hc hs hu hpos
  exact lt_irrefl _ (hb v c (admissible _ hc.continuous hs) hv
    (by simpa using hρ) (by simp) (by simpa using hρ))

variable {K : Type*} [TopologicalSpace K]

/-- Continuity in the Hᵐ topology for a continuous incoming family and
controls depending continuously on the parameter in L² of time. -/
theorem continuous_terminal (m : ℕ) (hm : 4 ≤ m) (g : Fin 2 → SmoothField)
    {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (X Y : K → Sobolev (m : ℝ)) (hX : Continuous X)
    (u : ∀ p, Trajectory m ν (physicalSpan g) T (X p) (Y p))
    (d : K → ℝ → Fin 2 → ℝ) (hd : ∀ p, ContDiff ℝ (⊤ : ℕ∞) (d p))
    (hs : ∀ p, tsupport (d p) ⊆ Ioo 0 T)
    (hrec : ∀ p t, (u p).force t = ∑ i, d p t i • g i)
    (hcont : ∀ p, Tendsto (fun q => ∫ t in Icc 0 T, ‖d q t - d p t‖ ^ 2) (𝓝 p) (𝓝 0)) :
    Continuous Y := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨ρ,hρ,hb⟩ := stable_at m hm g hν hT (u p) (d p) (hd p) (hs p) (hrec p) hε
  filter_upwards [Metric.tendsto_nhds.mp (hX.tendsto p) ρ hρ,
    (hcont p).eventually (Iio_mem_nhds hρ)] with q hx hq
  rw [dist_eq_norm] at hx ⊢
  exact hb (u q) (d q) (admissible _ (hd q).continuous (hs q)) (hrec q) hx
    ((((hd q).continuous.sub (hd p).continuous).norm.pow 2).integrableOn_Icc) hq

/-- Jointly continuous coefficients satisfy the required L² convergence.
The parameter space can be arbitrary. -/
theorem integral_tendsto {T : ℝ} (hT : 0 < T)
    (d : K → ℝ → Fin 2 → ℝ) (hcont : Continuous (Function.uncurry d)) (p : K) :
    Tendsto (fun q => ∫ t in Icc 0 T, ‖d q t - d p t‖ ^ 2) (𝓝 p) (𝓝 0) := by
  let f : K → ℝ → ℝ := fun q t => ‖d q t - d p t‖ ^ 2
  have hf : Continuous (Function.uncurry f) :=
    (hcont.sub (hcont.comp (continuous_const.prodMk continuous_snd))).norm.pow 2
  have hi := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf 0 T).tendsto p
  simpa [intervalIntegral.integral_of_le hT.le, integral_Icc_eq_integral_Ioc, f] using hi

/-- Continuity of endpoints for jointly continuous control families. -/
theorem continuous_terminal_of_joint (m : ℕ) (hm : 4 ≤ m) (g : Fin 2 → SmoothField)
    {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (X Y : K → Sobolev (m : ℝ)) (hX : Continuous X)
    (u : ∀ p, Trajectory m ν (physicalSpan g) T (X p) (Y p))
    (d : K → ℝ → Fin 2 → ℝ) (hd : ∀ p, ContDiff ℝ (⊤ : ℕ∞) (d p))
    (hs : ∀ p, tsupport (d p) ⊆ Ioo 0 T)
    (hrec : ∀ p t, (u p).force t = ∑ i, d p t i • g i)
    (hcont : Continuous (Function.uncurry d)) : Continuous Y :=
  continuous_terminal m hm g hν hT X Y hX u d hd hs hrec (integral_tendsto hT d hcont)

/-- The same prescribed physical pair and time interval work at every
parameter. The continuous endpoint map takes values in the subspace
of smooth divergence-free states with its Hᵐ topology. -/
theorem continuous_family (m : ℕ) (hm : 4 ≤ m) (g : Fin 2 → SmoothField)
    {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (X : C(K, smoothStates m))
    (d : K → ℝ → Fin 2 → ℝ) (hd : ∀ p, ContDiff ℝ (⊤ : ℕ∞) (d p))
    (hs : ∀ p, tsupport (d p) ⊆ Ioo 0 T)
    (hcont : ∀ p, Tendsto (fun q => ∫ t in Icc 0 T, ‖d q t - d p t‖ ^ 2) (𝓝 p) (𝓝 0)) :
    ∃ Y : C(K, smoothStates m), ∀ p,
      ∃ u : Trajectory m ν (physicalSpan g) T (X p).val (Y p).val,
        IsAdmissible T u.switches (d p) ∧ (∀ t, u.force t = ∑ i, d p t i • g i) := by
  have hex : ∀ p : K, ∃ y : smoothStates m,
      ∃ u : Trajectory m ν (physicalSpan g) T (X p).val y.val,
        ∀ t, u.force t = ∑ i, d p t i • g i := by
    intro p
    obtain ⟨v,hv,he⟩ := (mem_smoothStates_iff m _).mp (X p).property
    rw [← he]
    obtain ⟨z,w,hw⟩ := SmoothTrajectory.exists_trajectory m g hν hT v hv (d p) (hd p) (hs p)
    exact ⟨⟨z, w.state T, w.state_divergence T, w.terminal⟩, w, hw⟩
  choose y u hu using hex
  have hy : Continuous (fun p => (y p).val) := continuous_terminal m hm g hν hT
    (fun p => (X p).val) _ (continuous_subtype_val.comp X.continuous) u d hd hs hu hcont
  exact ⟨⟨y,Topology.IsInducing.subtypeVal.continuous_iff.mpr hy⟩,
    fun p => ⟨u p,admissible _ (hd p).continuous (hs p),hu p⟩⟩

/-- Linear interpolation of two smooth compactly supported controls. -/
def blend (a b : ℝ → Fin 2 → ℝ) (s t : ℝ) : Fin 2 → ℝ :=
  (1 - s) • a t + s • b t

@[simp] theorem blend_zero (a b : ℝ → Fin 2 → ℝ) : blend a b 0 = a := by
  funext t
  simp [blend]

@[simp] theorem blend_one (a b : ℝ → Fin 2 → ℝ) : blend a b 1 = b := by
  funext t
  simp [blend]

set_option maxHeartbeats 600000 in
/-- Any two smooth-control endpoints are joined by a continuous curve
of actual smooth-control endpoints. The parameter may run over all ℝ. -/
theorem path (m : ℕ) (hm : 4 ≤ m) (g : Fin 2 → SmoothField)
    {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (v₀ : SmoothField) (h₀ : ∀ p, divergence (v₀ : (ℝ × ℝ) → (ℝ × ℝ)) p = 0)
    {y₀ y₁ : Sobolev (m : ℝ)}
    (u₀ : Trajectory m ν (physicalSpan g) T (realize m v₀) y₀)
    (u₁ : Trajectory m ν (physicalSpan g) T (realize m v₀) y₁)
    (c₀ c₁ : ℝ → Fin 2 → ℝ)
    (hd₀ : ContDiff ℝ (⊤ : ℕ∞) c₀) (hs₀ : tsupport c₀ ⊆ Ioo 0 T)
    (hf₀ : ∀ t, u₀.force t = ∑ i, c₀ t i • g i)
    (hd₁ : ContDiff ℝ (⊤ : ℕ∞) c₁) (hs₁ : tsupport c₁ ⊆ Ioo 0 T)
    (hf₁ : ∀ t, u₁.force t = ∑ i, c₁ t i • g i) :
    ∃ Y : C(ℝ, smoothStates m), (Y 0).val = y₀ ∧ (Y 1).val = y₁ ∧ ∀ s : ℝ,
      ∃ u : Trajectory m ν (physicalSpan g) T (realize m v₀) (Y s).val,
      ∃ c : ℝ → Fin 2 → ℝ, IsAdmissible T u.switches c ∧ ContDiff ℝ (⊤ : ℕ∞) c ∧
        tsupport c ⊆ Ioo 0 T ∧ (∀ t, u.force t = ∑ i, c t i • g i) ∧
        c = blend c₀ c₁ s := by
  let X : C(ℝ, smoothStates m) :=
    ContinuousMap.const ℝ ⟨realize m v₀, realize_mem_smoothStates m v₀ h₀⟩
  have hd : ∀ s, ContDiff ℝ (⊤ : ℕ∞) (blend c₀ c₁ s) := fun s =>
    (contDiff_const.fun_smul hd₀).add (contDiff_const.fun_smul hd₁)
  have hs : ∀ s, tsupport (blend c₀ c₁ s) ⊆ Ioo 0 T := by
    intro s
    exact (tsupport_add _ _).trans (union_subset
      ((tsupport_smul_subset_right (fun _ => 1-s) c₀).trans hs₀)
      ((tsupport_smul_subset_right (fun _ => s) c₁).trans hs₁))
  have hcont : Continuous (Function.uncurry (blend c₀ c₁)) :=
    ((continuous_const.sub continuous_fst).smul (hd₀.continuous.comp continuous_snd)).add
      (continuous_fst.smul (hd₁.continuous.comp continuous_snd))
  obtain ⟨Y,hY⟩ := continuous_family m hm g hν hT X (blend c₀ c₁) hd hs
    (integral_tendsto hT _ hcont)
  refine ⟨Y,?_,?_,?_⟩
  · obtain ⟨w,_,hw⟩ := hY 0
    rw [blend_zero] at hw
    exact terminal_unique m hm g hν hT w u₀ c₀ hd₀ hs₀ hw hf₀
  · obtain ⟨w,_,hw⟩ := hY 1
    rw [blend_one] at hw
    exact terminal_unique m hm g hν hT w u₁ c₁ hd₁ hs₁ hw hf₁
  · intro s
    obtain ⟨w,ha,hw⟩ := hY s
    exact ⟨w,_,ha,hd s,hs s,hw,rfl⟩

end ControlFoundations.ScaleContinuity
