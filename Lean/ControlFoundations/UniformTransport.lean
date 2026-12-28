module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ReferenceStability
public import ControlFoundations.TransportHigh

/-!
# Continuous parameter families of singular Euler returns

The large common part of the applied force cancels in the difference
of two references. The remaining part has an L¹ norm bounded by a
constant times the difference of the amplitudes, uniformly in the
duration. This gives continuity for each positive duration and uniform
endpoint approximation on a compact parameter space as it shrinks.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.UniformTransport

open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev TorusSobolev
open CoreTransportSobolev PhysicalQuadratic PhysicalPhaseSpace
open PhysicalForcedReference ReturnClock TwoPulse TransportAvailability ReferenceStability
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

theorem force_error_bound {ν : ℝ} (hν : 0 < ν) (m : ℕ) (Y Z : SmoothField) :
    ∃ C > 0, ∀ δ : ℝ, 0 < δ → ∀ u v : SmoothField, ∀ hu : u ∈ solenoidalFields,
      ∀ hv : v ∈ solenoidalFields, ∀ b a : ℝ,
      (∫ t in Icc 0 δ, forceError m (reference hν Y Z u hu b δ)
        (reference hν Y Z v hv a δ) t) ≤ |b-a| * C := by
  obtain ⟨J,hJ⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    injectionPulse_contDiff.continuous.continuousOn
  have hJ' : 0 ≤ J := (norm_nonneg _).trans (hJ 0 ⟨le_rfl,zero_le_one⟩)
  let C := J * ‖realize m Z‖ + 1
  refine ⟨C,by unfold C; positivity,?_⟩
  intro δ hδ u v hu hv b a
  let U := reference hν Y Z u hu b δ
  let V := reference hν Y Z v hv a δ
  have hb : ∀ t ∈ Icc 0 δ, forceError m U V t ≤ |b-a| * C / δ := by
    intro t ht
    have ht' : t/δ ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg ht.1 hδ.le,(div_le_one hδ).mpr ht.2⟩
    change ‖realize m (force Y Z b δ t - force Y Z a δ t)‖ ≤ _
    rw [force,force,add_sub_add_left_eq_sub,map_sub,map_smul,map_smul,map_smul,map_smul,
      ← smul_sub,← sub_smul,← sub_mul,
      norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),
      Real.norm_eq_abs,abs_mul,div_eq_inv_mul (|b-a| * C) δ]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hδ.le)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hJt : |injectionPulse (t/δ)| ≤ J := by simpa using hJ _ ht'
    exact (mul_le_mul_of_nonneg_right hJt (norm_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hi := (forceError_continuous m U V).integrableOn_Icc (a := 0) (b := δ) (μ := volume)
  have h := setIntegral_mono_on hi (integrableOn_const (C := |b-a| * C / δ)
    isCompact_Icc.measure_ne_top) measurableSet_Icc hb
  rwa [setIntegral_const,Real.volume_real_Icc_of_le hδ.le,sub_zero,smul_eq_mul,
    mul_div_cancel₀ _ hδ.ne'] at h

theorem continuous_endpoint {K : Type*} [TopologicalSpace K] {ν δ : ℝ}
    (hν : 0 < ν) (hδ : 0 < δ) (m : ℕ) (hm : 4 ≤ m)
    (Y Z : SmoothField) (v : K → SmoothField) (hv : ∀ p, v p ∈ solenoidalFields)
    (amp : K → ℝ) (hc : Continuous (fun p => realize m (v p))) (ha : Continuous amp) :
    Continuous (fun p => realize m ((reference hν Y Z (v p) (hv p) (amp p) δ).state δ)) := by
  let R := fun p => reference hν Y Z (v p) (hv p) (amp p) δ
  obtain ⟨C,hC,hbound⟩ := force_error_bound hν m Y Z
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M,hM,hb⟩ := (R p).exists_state_bound (m+3)
  obtain ⟨ρ,hρ,hstable⟩ := stable m hm hν.le (B := M*δ) (τ := δ) hε
  filter_upwards [Metric.tendsto_nhds.mp (hc.tendsto p) ρ hρ,
    Metric.tendsto_nhds.mp (ha.tendsto p) (ρ/C) (div_pos hρ hC)] with q hx hy
  rw [dist_eq_norm] at hx ⊢
  rw [Real.dist_eq] at hy
  refine hstable hδ le_rfl hM le_rfl (R q) (R p) hb ?_ ?_
  · simpa only [R,reference_initial] using hx
  · exact (hbound δ hδ _ _ (hv q) (hv p) _ _).trans_lt ((lt_div_iff₀ hC).mp hy)

theorem endpoint_close_near {ν : ℝ} (hν : 0 < ν) (m : ℕ) (hm : 4 ≤ m)
    (Y : SmoothField) (W : ℝ → SmoothField)
    (hY : Y ∈ solenoidalFields)
    (hstat : ∀ n : ℕ, selfConvection n Y (smooth _) (periodic _) = 0)
    (hkernel : ∀ n : ℕ, projectedMixed n Y (PhysicalAffineReference.laplacian Y)
      (smooth _) (smooth _) (periodic _) (periodic _) = 0)
    (hWd : ∀ s ∈ Icc (0 : ℝ) 1, W s ∈ solenoidalFields)
    (hW : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => realize n (W t))
        (-projectedMixed n Y (W s) (smooth _) (smooth _) (periodic _) (periodic _)) s)
    (v : SmoothField) (hv : v ∈ solenoidalFields) (amp : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ δ : ℝ, 0 < δ → δ < ρ → ∀ u : SmoothField, ∀ hu : u ∈ solenoidalFields,
      ∀ b : ℝ, ‖realize m u - realize m v‖ < ρ → |b - amp| < ρ →
      ‖realize m ((reference hν Y (W 0) u hu b δ).state δ) -
        (realize m v + amp • realize m (W 1))‖ < ε := by
  have he := half_pos hε
  obtain ⟨B,hB⟩ := TransportHigh.bounded hν (m+3) (by omega) Y W hY hstat hkernel hWd hW v hv amp
  obtain ⟨C,hC,hbound⟩ := force_error_bound hν m Y (W 0)
  obtain ⟨s,hs,hstable⟩ := stable m hm hν.le (B := B) (τ := 1) he
  have hlim := endpoint_tendsto hν m (by omega) Y W hY hstat hkernel hWd hW v hv amp
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨r,hr,hnear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hsmall.and (hB.and (Metric.tendsto_nhds.mp hlim _ he)))
  refine ⟨min r (min s (s/C)),lt_min hr (lt_min hs (div_pos hs hC)),?_⟩
  intro δ hδ hδ' u hu b hx hy
  obtain ⟨hδ₁,⟨M,hM,hM',hb⟩,he'⟩ := hnear ⟨hδ,hδ'.trans_le (min_le_left _ _)⟩
  let R := reference hν Y (W 0) v hv amp δ
  let U := reference hν Y (W 0) u hu b δ
  have hx' : ‖realize m (U.state 0) - realize m (R.state 0)‖ < s := by
    rw [show U.state 0 = u from reference_initial hν _ _ _ hu _ _,
      show R.state 0 = v from reference_initial hν _ _ _ hv _ _]
    exact (hx.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hy' : |b - amp| < s/C :=
    (hy.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have herr := hstable hδ hδ₁.le hM hM' U R hb hx'
    ((hbound δ hδ u v hu hv b amp).trans_lt ((lt_div_iff₀ hC).mp hy'))
  rw [← dist_eq_norm] at herr ⊢
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add herr he').trans_eq (add_halves ε))

set_option maxHeartbeats 650000 in
/-- A common time threshold over a compact family of inputs and amplitudes.
Perturbations of the incoming family are measured at the lower order m. -/
theorem endpoint_near {K : Type*} [TopologicalSpace K] [CompactSpace K] {ν : ℝ} (hν : 0 < ν) (m : ℕ) (hm : 4 ≤ m)
    (Y : SmoothField) (W : ℝ → SmoothField)
    (hY : Y ∈ solenoidalFields)
    (hstat : ∀ n : ℕ, selfConvection n Y (smooth _) (periodic _) = 0)
    (hkernel : ∀ n : ℕ, projectedMixed n Y (PhysicalAffineReference.laplacian Y)
      (smooth _) (smooth _) (periodic _) (periodic _) = 0)
    (hWd : ∀ s ∈ Icc (0 : ℝ) 1, W s ∈ solenoidalFields)
    (hW : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => realize n (W t))
        (-projectedMixed n Y (W s) (smooth _) (smooth _) (periodic _) (periodic _)) s)
    (v : K → SmoothField) (hv : ∀ p, v p ∈ solenoidalFields) (amp : K → ℝ)
    (hc : Continuous (fun p => realize m (v p))) (ha : Continuous amp) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ δ : ℝ, 0 < δ → δ < ρ → ∀ p : K, ∀ u : SmoothField,
      ∀ hu : u ∈ solenoidalFields, ‖realize m u - realize m (v p)‖ < ρ →
      ‖realize m ((reference hν Y (W 0) u hu (amp p) δ).state δ) -
        (realize m (v p) + amp p • realize m (W 1))‖ < ε := by
  classical
  have he := half_pos hε
  choose r hr hs using fun p => endpoint_close_near hν m hm Y W hY hstat hkernel hWd hW
    (v p) (hv p) (amp p) he
  let F := fun p => realize m (v p) + amp p • realize m (W 1)
  have hF : Continuous F := hc.add (ha.smul continuous_const)
  let U := fun q => {p | dist (realize m (v p)) (realize m (v q)) < r q/2 ∧
    dist (amp p) (amp q) < r q ∧ dist (F p) (F q) < ε/2}
  have ho : ∀ q, IsOpen (U q) := fun q =>
    (isOpen_lt (hc.dist continuous_const) continuous_const).inter
      ((isOpen_lt (ha.dist continuous_const) continuous_const).inter
        (isOpen_lt (hF.dist continuous_const) continuous_const))
  have hcover : univ ⊆ ⋃ q, U q := by
    intro p _
    refine mem_iUnion_of_mem p ?_
    simp only [U,mem_ofPred_eq,dist_self]
    exact ⟨half_pos (hr p),hr p,he⟩
  obtain ⟨s,hs'⟩ := isCompact_univ.elim_finite_subcover U ho hcover
  have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ q ∈ s, ρ < r q/2 :=
    (eventually_all_finset s).mpr fun q _ => nhdsWithin_le_nhds (Iio_mem_nhds (half_pos (hr q)))
  obtain ⟨ρ,hρ,hρ'⟩ := (eventually_mem_nhdsWithin.and hsmall).exists
  refine ⟨ρ,hρ,?_⟩
  intro δ hδ hδ' p u hu hx
  obtain ⟨q,hq⟩ := mem_iUnion.mp (hs' (mem_univ p))
  obtain ⟨hqs,hxq,haq,hFq⟩ := mem_iUnion.mp hq
  have h₁ := hρ' q hqs
  have h₂ : ‖realize m u - realize m (v q)‖ < r q := by
    rw [← dist_eq_norm] at hx ⊢
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hx.trans h₁) hxq).trans_eq (add_halves _))
  rw [Real.dist_eq] at haq
  have hh := hs q δ hδ ((hδ'.trans h₁).trans (half_lt_self (hr q))) u hu (amp p) h₂ haq
  rw [← dist_eq_norm] at hh ⊢
  exact (dist_triangle_right _ _ _).trans_lt ((add_lt_add hh hFq).trans_eq (add_halves _))

end ControlFoundations.UniformTransport
