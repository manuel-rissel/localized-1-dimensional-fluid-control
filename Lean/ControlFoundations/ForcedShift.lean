module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.UniformQuadratic
public import ControlFoundations.PairedFree
public import ControlFoundations.ForcedPhase

/-!
# Smooth comparisons for a large shift from a rough compact family

Each comparison starts from a smooth centre chosen before the time step.
The high norm on a short free arc is at most the reciprocal of its
duration. Consequently the stability exponent can be bounded independently
of the high norms of the finite set of centres.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForcedSpace

open Set Filter Metric Families FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalQuadratic ShiftedHighBound ShiftedRemainderFromFree PhysicalFreePulse
open PhysicalPulseBounds HigherEnergyEvolution DerivativeEnergyNorm
open ForcedEvolution (phase)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 600000

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {m : ℕ} {ν : ℝ}

private theorem scaled_high (n : ℕ) (hn : 4 ≤ n) (D : SmoothFreeEvolution.Data ν)
    (hν : 0 ≤ ν) (v ζ : SmoothField) (hv : v ∈ solenoidalFields)
    (hζ : ζ ∈ solenoidalFields) {δ : ℝ} (hδ : 0 < δ)
    (hs : δ ≤ shiftedThreshold n ζ (smooth _) (periodic _) ν ‖realize n v‖)
    (hsmall : Real.sqrt δ * (shiftedUniformBound n ζ (smooth _) (periodic _) ν ‖realize n v‖ +
      ‖realize n ζ‖) ≤ 1) :
    ∀ t ∈ Icc 0 δ, ‖realize n (physicalCurve D v ζ δ t)‖ ≤ δ⁻¹ := by
  let H := shiftedUniformBound n ζ (smooth _) (periodic _) ν ‖realize n v‖
  have hH : 0 ≤ H := uniformHighBound_nonneg _ _ _ _
  have hr := Real.sqrt_pos.mpr hδ
  have hi := shiftedInitial_divergence v ζ δ hv hζ
  have hb := high_norm_le_of_physical_free_sqrt n hn ζ v (physicalCurve D v ζ δ)
    hδ hν hζ (D.divergence _ hi) (physicalCurve_initial D v ζ δ) hs
    (fun t ht => (D.hasDerivAt _ hi n t ht.1).differentiableAt)
    (fun t ht => SmoothFreeEvolution.residual_eq_zero D n _ hi t ht.1)
  intro t ht
  have h := hb (t/δ) ⟨div_nonneg ht.1 hδ.le,(div_le_one hδ).mpr ht.2⟩
  rw [realize_remainder,Real.sq_sqrt hδ.le,mul_div_cancel₀ _ hδ.ne'] at h
  have he : (Real.sqrt δ)⁻¹ * δ = Real.sqrt δ := by
    field_simp
    nlinarith [Real.sq_sqrt hδ.le]
  have hd : δ ≤ Real.sqrt δ := by
    have hr' := Real.sqrt_le_one.mpr (hs.trans (shiftedThreshold_le_one _ _ _ _ _ _))
    nlinarith only [mul_le_of_le_one_right hr.le hr', Real.sq_sqrt hδ.le]
  calc
    _ ≤ ‖realize n (physicalCurve D v ζ δ t) - (Real.sqrt δ)⁻¹ • realize n ζ‖ +
        ‖(Real.sqrt δ)⁻¹ • realize n ζ‖ := norm_le_norm_sub_add _ _
    _ ≤ H + (Real.sqrt δ)⁻¹ * ‖realize n ζ‖ :=
      add_le_add h (by rw [norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)])
    _ ≤ δ⁻¹ := by
      rw [← one_div δ, le_div_iff₀ hδ,add_mul,mul_right_comm (Real.sqrt δ)⁻¹,he,mul_comm H]
      rw [mul_add] at hsmall
      exact (add_le_add (mul_le_mul_of_nonneg_right hd hH) le_rfl).trans hsmall

private theorem centre [Nonempty K] (D : SmoothFreeEvolution.Data ν) (hν : 0 < ν) (hm : 1 ≤ m)
    (v : SmoothField) (hv : v ∈ solenoidalFields)
    (ζ : K → SmoothField) (hζ : ∀ p, ζ p ∈ solenoidalFields)
    (hcζ : ∀ n, Continuous (fun p => realize n (ζ p))) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ δ : ℝ, 0 < δ → δ < ρ → ∀ p : K,
      (∀ t ∈ Icc 0 δ, ‖realize (m+3) (physicalCurve D v (ζ p) δ t)‖ ≤ δ⁻¹) ∧
      ‖realize m (physicalCurve D v (ζ p) δ δ) - (Real.sqrt δ)⁻¹ • realize m (ζ p) -
        (realize m v - selfConvection m (ζ p) (smooth _) (periodic _))‖ < ε := by
  obtain ⟨L,C,hL,hC,hb⟩ := UniformQuadratic.common_bounds m (m+3) ν v ζ hcζ
  let r := min 1 ε / (C+1)
  have hr : 0 < r := div_pos (lt_min zero_lt_one hε) (by positivity)
  refine ⟨min L (r^2),lt_min hL (sq_pos_of_pos hr),?_⟩
  intro δ hδ hd p
  have hs := (hd.le.trans (min_le_left _ _)).trans (hb p).1
  have hr' : Real.sqrt δ < r := (Real.sqrt_lt hδ.le hr.le).mpr
    (hd.trans_le (min_le_right _ _))
  have hC' : Real.sqrt δ * C < min 1 ε :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)).trans_lt
      ((lt_div_iff₀ (by positivity : 0 < C+1)).mp hr')
  refine ⟨scaled_high (m+3) (by omega) D hν.le v (ζ p) hv (hζ p) hδ hs
    ((mul_le_mul_of_nonneg_left (hb p).2.1 (Real.sqrt_nonneg _)).trans
      (hC'.le.trans (min_le_left _ _))),?_⟩
  have hnom := (affine_error_le D m (m+3) (by omega) (by omega)
    v (ζ p) hv (hζ p) hδ hν.le hs 1 ⟨zero_le_one,le_rfl⟩).trans_lt
    ((mul_le_mul_of_nonneg_left (hb p).2.2 (Real.sqrt_nonneg _)).trans_lt hC')
  rw [pulseRemainder,realize_remainder,Real.sq_sqrt hδ.le,mul_one,one_smul] at hnom
  exact hnom.trans_le (min_le_right _ _)

/-- At each parameter the prescribed-force comparison can use a different
smooth initial field. The common upper bound is fixed before the free arc. -/
theorem shifted_centres (D : SmoothFreeEvolution.Data ν) (hν : 0 < ν) (hm : 1 ≤ m)
    (U : C(K,phase m)) (ζ : K → SmoothField) (hζ : ∀ p, ζ p ∈ solenoidalFields)
    (hcζ : ∀ n, Continuous (fun p => realize n (ζ p))) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ δ : ℝ, 0 < δ → δ < ρ → ∀ p : K, ∃ w ∈ solenoidalFields,
      ‖(U p).val + (Real.sqrt δ)⁻¹ • realize m (ζ p) - realize m w‖ < ε ∧
      (∀ t ∈ Icc 0 δ, ‖realize (m+3) (D.curve w t)‖ ≤ δ⁻¹) ∧
      ‖realize m (D.curve w δ) - (Real.sqrt δ)⁻¹ • realize m (ζ p) -
        ((U p).val - selfConvection m (ζ p) (smooth _) (periodic _))‖ < ε := by
  have he := half_pos hε
  have happ (p : K) : ∃ v ∈ solenoidalFields, dist (U p).val (realize m v) < ε/2/2 := by
    have hx : (U p).val ∈ closure (smoothStates m : Set (Sobolev (m : ℝ))) := (U p).property
    obtain ⟨y,hy,ht⟩ := Metric.mem_closure_iff.mp hx _ (half_pos he)
    obtain ⟨v,hv,rfl⟩ := (mem_smoothStates_iff m y).mp hy
    exact ⟨v,hv,ht⟩
  choose v hv hv' using happ
  choose a ha hcentre using fun q : K => @centre K _ _ m ν ⟨q⟩ D hν hm (v q) (hv q) ζ hζ hcζ _ he
  obtain ⟨ρ,hρ,hcover⟩ := SmoothFamily.common_radius U a ha (half_pos he)
  refine ⟨ρ,hρ,?_⟩
  intro δ hδ hd p
  obtain ⟨q,hq,hpq⟩ := hcover p
  have hclose : dist (U p).val (realize m (v q)) < ε/2 :=
    (dist_triangle _ (U q).val _).trans_lt
      ((add_lt_add (hpq.trans_le (min_le_right _ _)) (hv' q)).trans_eq (add_halves _))
  obtain ⟨hb,hc⟩ := hcentre q δ hδ ((hd.trans hq).trans (half_lt_self (ha q))) p
  refine ⟨shiftedInitial (v q) (ζ p) δ,shiftedInitial_divergence _ _ _ (hv q) (hζ p),?_,hb,?_⟩
  · rw [shiftedInitial,map_add,map_smul,add_sub_add_right_eq_sub,← dist_eq_norm]
    exact hclose.trans (half_lt_self hε)
  · rw [← dist_eq_norm] at hc ⊢
    refine (dist_triangle _ (realize m (v q) -
      selfConvection m (ζ p) (smooth _) (periodic _)) _).trans_lt ?_
    rw [dist_sub_right,dist_comm (realize m (v q))]
    exact (add_lt_add hc hclose).trans_eq (add_halves _)

private theorem scaled_rate (m : ℕ) {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) (hd : δ ≤ 1) :
    ForcedStability.rate m ν (δ⁻¹+1) * δ ≤ ForcedStability.rate m ν 2 := by
  have hc := mul_le_of_le_one_right (add_nonneg (ForcedStability.selfRate_nonneg m hν) hν.le) hd
  have hb : (δ⁻¹+1)*δ ≤ 2 := by rw [add_mul,inv_mul_cancel₀ hδ.ne',one_mul]; linarith
  have hbg := mul_le_mul_of_nonneg_left hb (backgroundCoefficient_nonneg m zero_le_one)
  unfold ForcedStability.rate backgroundCoefficient at *
  linarith only [hc,hbg]

/-- The free endpoint is close to every admissible smooth comparison at
the requested accuracy, using a single tolerance for all start times. -/
theorem shifted_stability (m : ℕ) (hν : 0 < ν) {Q : ℝ → ℝ} {T : ℝ}
    (hQ : ContinuousOn Q (Icc 0 T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ {a δ : ℝ}, 0 ≤ a → 0 < δ → δ < ρ → a+δ ≤ T →
      ∀ x : Sobolev (m:ℝ), ‖x‖ < ρ →
      Real.exp (ForcedStability.rate m ν (δ⁻¹+1)*δ) *
        (energyNorm m x ^ 2 + (Q (a+δ) - Q a)) < min (1/2) (ε^2) := by
  let C := ForcedStability.rate m ν 2
  let size := fun r : ℝ => Real.exp C * ((comparisonConstant m * r)^2 + r)
  have hc : Continuous size := by unfold size; fun_prop
  have hzero : size 0 < min (1/2) (ε^2) := by
    simpa [size] using lt_min (by norm_num : (0:ℝ) < 1/2) (sq_pos_of_pos hε)
  have hn : ∀ᶠ r : ℝ in 𝓝[>] 0, size r < min (1/2) (ε^2) :=
    nhdsWithin_le_nhds (hc.continuousAt.eventually (Iio_mem_nhds hzero))
  obtain ⟨r,hr,hsize⟩ := (eventually_mem_nhdsWithin.and hn).exists
  have hr' : 0 < r := hr
  obtain ⟨s,hs,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hQ) r hr'
  refine ⟨min r (min s 1),lt_min hr' (lt_min hs zero_lt_one),?_⟩
  intro a δ ha hδ hd ht x hx
  have hs' := (hd.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hd' := (hd.le.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hq := h (a+δ) ⟨by linarith,ht⟩ a ⟨ha,by linarith⟩ (by
    rwa [Real.dist_eq, add_sub_cancel_left,abs_of_pos hδ])
  rw [Real.dist_eq] at hq
  have hx' := pow_le_pow_left₀ (energyNorm_nonneg m x) ((energyNorm_le m x).trans
    (mul_le_mul_of_nonneg_left (hx.le.trans (min_le_left _ _)) (comparisonConstant_nonneg _))) 2
  refine lt_of_le_of_lt ?_ hsize
  exact (mul_le_mul_of_nonneg_left (add_le_add hx' ((le_abs_self _).trans hq.le))
    (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (scaled_rate m hν hδ hd')) (add_nonneg (sq_nonneg _) hr'.le))

/-- Fix the duration of the middle arc before the first jump. The arc
itself may depend on the actual perturbed input. Shortening it at the
far end leaves time for the reverse jump. -/
theorem relates_of_short_word {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : Evolution X) {U W Z : X} (hid : e.Relates W W)
    (hshift : ∀ (V : X) (r : ℝ), e.Relates V (V + r • Z))
    (hword : ∀ ε > 0, ∃ ρ > 0, ∀ δ : ℝ, 0 < δ → δ < ρ →
      ∀ a : ℝ, 0 ≤ a → a+δ ≤ e.terminalTime →
      ∀ x : X, dist x (U + (Real.sqrt δ)⁻¹ • Z) < ρ →
        ∃ y, PairedMesh.Shortens e a (a+δ) x y ∧ dist (y + (-(Real.sqrt δ)⁻¹) • Z) W < ε) :
    e.Relates U W := by
  intro ε hε
  obtain ⟨ρ,hρ,hfill⟩ := hid ε hε
  obtain ⟨η,hη,hstep⟩ := hword ρ hρ
  refine ⟨min ρ (η/2),lt_min hρ (half_pos hη),?_⟩
  intro a b ha hb hab hlen U' hU'
  let δ := (b-a)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hab)
  have hδ' : δ < b-a := half_lt_self (sub_pos.mpr hab)
  have hd := (hδ'.trans (hlen.trans_le (min_le_right _ _))).trans (half_lt_self hη)
  let c := (Real.sqrt δ)⁻¹
  obtain ⟨d,hd',hfirst⟩ := hshift U' c _ (half_pos hη)
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hd' (sub_pos.mpr hδ'))
  rw [lt_min_iff] at hs'
  have hend : a+s+δ < b := by linarith
  have has : 0 ≤ a+s := by linarith
  obtain ⟨x,hx,hx'⟩ := hfirst a (a+s) ha ((show a+s < b by linarith).le.trans hb)
    (by linarith) (by linarith) U' (by simpa using hd')
  have hdist : dist x (U+c • Z) < η := by
    refine (dist_triangle _ (U'+c • Z) _).trans_lt ?_
    rw [dist_add_right]
    exact (add_lt_add hx' (hU'.trans_le (min_le_right _ _))).trans_eq (add_halves _)
  obtain ⟨y,hy,hy'⟩ := hstep δ hδ hd (a+s) has (hend.le.trans hb) x hdist
  obtain ⟨z,hz,hz'⟩ := PairedMesh.implement has (hend.le.trans hb) hy
    (hshift y (-c)) (isOpen_ball (x := W) (ε := ρ)) hy'
  have hl := hlen.trans_le (min_le_left _ _)
  obtain ⟨V,hV,hV'⟩ := hfill (a+s+δ) b (by linarith) hb hend (by linarith) z hz'
  exact ⟨V,e.concatenate (e.concatenate hx hz) hV,hV'⟩

end ControlFoundations.ForcedSpace
