module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Linarith

/-!
# Thin boundary layers under time compression

The scalar comparison for a thin layer needs only integrability of the drift
error and the additive remainder. In particular, no pointwise-in-time
regularity of the external force is used. The local estimate is assumed
only while the layer lies in the collar. The no-exit conclusion, and the
effect of unscaling the exponentially small terminal trace, are proved here.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary

open MeasureTheory Set Filter
open scoped Topology

/-- Integrated drift error in fast time. -/
def accumulated (e : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, e s

/-- Majorant for the drift error obtained by integrating the residual
over the full time interval. The extra σ gives strict comparison. -/
def layerBudget (S C σ : ℝ) (g : ℝ → ℝ) : ℝ :=
  (1 + C * S) * σ + accumulated g S

/-- A drift estimate valid only inside a fixed collar. Here R is the
collar width divided by the constant in the radius formula. -/
structure LayerEstimate (S C R σ : ℝ) (e g : ℝ → ℝ) : Prop where
  positive : 0 < σ
  int_e : IntegrableOn e (Icc 0 S)
  int_g : IntegrableOn g (Icc 0 S)
  e_nonneg : 0 ≤ᵐ[volume.restrict (Icc 0 S)] e
  g_nonneg : 0 ≤ᵐ[volume.restrict (Icc 0 S)] g
  bound : ∀ᵐ t ∂volume.restrict (Icc 0 S),
    accumulated e t + σ < R → e t ≤ C * (accumulated e t + σ) + g t

/-- Gronwall comparison up to first exit. The strict estimate on the
whole interval is deduced from the inequality inside the collar alone. -/
theorem layer_bootstrap {S C R σ : ℝ} {e g : ℝ → ℝ}
    (hS : 0 ≤ S) (hC : 0 ≤ C) (h : LayerEstimate S C R σ e g)
    (hsmall : layerBudget S C σ g * Real.exp (C * S) + σ < R) :
    ∀ t ∈ Icc 0 S, accumulated e t < layerBudget S C σ g * Real.exp (C * t) := by
  let b := layerBudget S C σ g
  have hgS : 0 ≤ accumulated g S :=
    intervalIntegral.integral_nonneg_of_ae_restrict hS h.g_nonneg
  have hb : 0 ≤ b :=
    add_nonneg (mul_nonneg (add_nonneg zero_le_one (mul_nonneg hC hS)) h.positive.le) hgS
  let B := fun s : ℝ => b * Real.exp (C * s)
  have hB : Continuous B :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hc : ContinuousOn (accumulated e) (Icc 0 S) := by
    have hi : IntegrableOn e (uIcc 0 S) := by rw [uIcc_of_le hS]; exact h.int_e
    have H := intervalIntegral.continuousOn_primitive_interval hi
    rw [uIcc_of_le hS] at H
    exact H
  let bad := Icc 0 S ∩ (fun s => accumulated e s - B s) ⁻¹' Ici 0
  have hbad : IsCompact bad :=
    isCompact_Icc.of_isClosed_subset
      ((hc.sub hB.continuousOn).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  intro u hu
  by_contra! hfail
  obtain ⟨t,ht⟩ := hbad.exists_isLeast ⟨u, hu, sub_nonneg.mpr hfail⟩
  have ht0 := ht.1.1.1
  have htS := ht.1.1.2
  have hearly : ∀ s ∈ Ico 0 t, accumulated e s < B s := by
    intro s hs
    by_contra! hs'
    exact hs.2.not_ge (ht.2 ⟨⟨hs.1, hs.2.le.trans htS⟩, sub_nonneg.mpr hs'⟩)
  have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc le_rfl htS
  have hi : IntervalIntegrable e volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr (h.int_e.mono_set hsub)
  have hj : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr (h.int_g.mono_set hsub)
  have hmain : accumulated e t ≤
      ∫ s in (0:ℝ)..t, C * (B s + σ) + g s := by
    apply intervalIntegral.integral_mono_ae_restrict ht0 hi
      (((continuous_const.mul (hB.add continuous_const)).intervalIntegrable _ _).add hj)
    rw [← restrict_Ico_eq_restrict_Icc]
    have hsub' : Ico 0 t ⊆ Icc 0 S := Ico_subset_Icc_self.trans hsub
    filter_upwards [ae_restrict_mem measurableSet_Ico,
      ae_restrict_of_ae_restrict_of_subset hsub' h.bound] with s hs he
    have hle : B s ≤ b * Real.exp (C * S) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsub' hs).2 hC)) hb
    have hsR : accumulated e s + σ < R :=
      (add_le_add_left ((hearly s hs).le.trans hle) σ).trans_lt hsmall
    exact (he hsR).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (add_le_add_left (hearly s hs).le σ) hC) _)
  have heq : C * (∫ s in (0:ℝ)..t, B s) = b * (Real.exp (C * t) - 1) := by
    dsimp only [B]
    rw [intervalIntegral.integral_const_mul, mul_left_comm,
      intervalIntegral.mul_integral_comp_mul_left, mul_zero, integral_exp, Real.exp_zero]
  have hg : accumulated g t ≤ accumulated g S :=
    intervalIntegral.integral_mono_interval le_rfl ht0 htS
      (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self h.g_nonneg)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr h.int_g)
  have hBσ : IntervalIntegrable (fun s => C * (B s + σ)) volume 0 t :=
    ((continuous_const.mul (hB.add continuous_const)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add hBσ hj,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (hB.intervalIntegrable _ _) (intervalIntegrable_const (c := σ)),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_add, heq] at hmain
  have hge : b * Real.exp (C * t) ≤ accumulated e t := sub_nonneg.mp ht.1.2
  have hbt : b = (1 + C * S) * σ + accumulated g S := rfl
  change accumulated e t ≤ _ + accumulated g t at hmain
  linarith [h.positive, mul_le_mul_of_nonneg_left htS (mul_nonneg hC h.positive.le)]

/-- The terminal comparison is used at the physical amplitude, which
has the additional factor δ⁻¹. -/
theorem unscale_exponential {c : ℝ} (hc : 0 < c) :
    Tendsto (fun δ : ℝ => δ⁻¹ * Real.exp (-c / Real.sqrt δ))
      (𝓝[>] 0) (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc).comp
    (Real.tendsto_sqrt_atTop.comp tendsto_inv_nhdsGT_zero)
  refine ht.congr' ?_
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  filter_upwards [hpos] with δ hδ
  simp only [Function.comp_apply, Real.rpow_two, inv_pow, Real.sq_sqrt hδ.le,
    Real.sqrt_inv, div_eq_mul_inv]

/-- The two boundary layer limits follow from the pointwise layer estimate and
the final outward comparison, even if those estimates hold only below the
fixed threshold R. The radius offset σ can be any positive scale tending
to zero, for instance δ^(1/4) for the diffusive layer. -/
theorem layer_drift_and_trace {S C R c M : ℝ} {σ β : ℝ → ℝ} {e g : ℝ → ℝ → ℝ}
    (hS : 0 ≤ S) (hC : 0 ≤ C) (hR : 0 < R) (hc : 0 < c)
    (hσ : Tendsto σ (𝓝[>] 0) (𝓝 0))
    (hg : Tendsto (fun δ => accumulated (g δ) S) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ δ in 𝓝[>] 0, LayerEstimate S C R (σ δ) (e δ) (g δ))
    (ht : ∀ᶠ δ in 𝓝[>] 0, accumulated (e δ) S + σ δ < R →
      0 ≤ β δ ∧ β δ ≤ M * Real.exp (-c / Real.sqrt δ)) :
    Tendsto (fun δ => accumulated (e δ) S) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun δ => δ⁻¹ * β δ) (𝓝[>] 0) (𝓝 0) := by
  have hb : Tendsto (fun δ => layerBudget S C (σ δ) (g δ) * Real.exp (C*S))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [layerBudget, mul_zero, add_zero, zero_mul] using
      (((hσ.const_mul (1+C*S)).add hg).mul_const (Real.exp (C*S)))
  have hsmall : ∀ᶠ δ in 𝓝[>] 0, layerBudget S C (σ δ) (g δ) * Real.exp (C*S) + σ δ < R :=
    (hb.add hσ).eventually (gt_mem_nhds (by simpa only [zero_add] using hR))
  have hE : Tendsto (fun δ => accumulated (e δ) S) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hb
    · filter_upwards [h] with δ hδ
      exact intervalIntegral.integral_nonneg_of_ae_restrict hS hδ.e_nonneg
    · filter_upwards [h,hsmall] with δ hδ hs
      exact (layer_bootstrap hS hC hδ hs S (right_mem_Icc.mpr hS)).le
  refine ⟨hE, ?_⟩
  have hterm : ∀ᶠ δ in 𝓝[>] 0, 0 ≤ β δ ∧ β δ ≤ M * Real.exp (-c / Real.sqrt δ) := by
    filter_upwards [ht, (hE.add hσ).eventually
      (gt_mem_nhds (show (0:ℝ)+0 < R by simpa using hR))] with δ htδ hδ
    exact htδ hδ
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hlim := (unscale_exponential hc).const_mul M
  rw [mul_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hterm, hpos] with δ hδ hp
    exact mul_nonneg (inv_nonneg.mpr hp.le) hδ.1
  · filter_upwards [hterm, hpos] with δ hδ hp
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left hδ.2 (inv_nonneg.mpr hp.le)

/-- The physical forcing integral on a compressed time interval vanishes
for every fixed square-integrable body force, without a time trace at b. -/
theorem compressed_force_integral {H : Type*} [NormedAddCommGroup H]
    {F : ℝ → H} {S T b : ℝ} (hS : 0 ≤ S) (hb : 0 < b) (hbT : b ≤ T)
    (hF : MemLp F 2 (volume.restrict (Icc 0 T))) :
    Tendsto (fun δ : ℝ => ∫ t in b - δ*S..b, ‖F t‖^2) (𝓝[>] 0) (𝓝 0) := by
  have hi : IntegrableOn (fun t => ‖F t‖^2) (Icc 0 T) :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hj : IntegrableOn (fun t => ‖F t‖^2) (uIcc 0 b) := by
    rw [uIcc_of_le hb.le]
    exact hi.mono_set (Icc_subset_Icc le_rfl hbT)
  have hc := intervalIntegral.continuousOn_primitive_interval_left hj
  rw [uIcc_of_le hb.le] at hc
  have ht : Tendsto (fun δ : ℝ => b - δ*S) (𝓝[>] 0) (𝓝 b) := by
    have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul, sub_zero] using (h0.mul_const S).const_sub b
  have hw : Tendsto (fun δ : ℝ => b - δ*S) (𝓝[>] 0) (𝓝[Icc 0 b] b) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
    have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    filter_upwards [hp, ht.eventually (lt_mem_nhds hb)] with δ hδ hleft
    exact ⟨hleft.le, sub_le_self _ (mul_nonneg hδ.le hS)⟩
  simpa only [Function.comp_def, intervalIntegral.integral_same] using
    (hc b (right_mem_Icc.mpr hb.le)).tendsto.comp hw

/-- The zero-initial-value case of the scalar comparison makes the entire contribution
of the body force small. The upper bound can be applied at any time in the
compressed interval, or to a uniform norm. -/
theorem force_only_tends_zero {H : Type*} [NormedAddCommGroup H]
    {F : ℝ → H} {S T b ν : ℝ} {z : ℝ → ℝ}
    (hS : 0 ≤ S) (hb : 0 < b) (hbT : b ≤ T)
    (hF : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hz : ∀ᶠ δ in 𝓝[>] 0, 0 ≤ z δ ∧
      (z δ)^2 ≤ ν⁻¹ * ∫ t in b - δ*S..b, ‖F t‖^2) :
    Tendsto z (𝓝[>] 0) (𝓝 0) := by
  have hlim := Real.continuous_sqrt.continuousAt.tendsto.comp
    ((compressed_force_integral hS hb hbT hF).const_mul ν⁻¹)
  rw [mul_zero, Real.sqrt_zero] at hlim
  refine squeeze_zero' (hz.mono fun _ h => h.1) ?_ hlim
  filter_upwards [hz] with δ hδ
  exact (Real.sqrt_sq hδ.1).symm.le.trans (Real.sqrt_le_sqrt hδ.2)

/-- Pointwise sign of the conjugated parabolic operator on the moving
tube. Here d is the distance to the path, P is the radial drift pairing,
L bounds the reference Lipschitz constant and e the drift discrepancy. -/
theorem tube_barrier_sign {r r' d L e P ε : ℝ}
    (hd : 0 ≤ d) (hdr : d ≤ r) (hL : 0 ≤ L) (he : 0 ≤ e)
    (hP : -(d * (L*d + e)) ≤ P) (hr : r' = -(3 + L)*r - e)
    (hε : 2*ε ≤ r^2) :
    0 ≤ 2*P - 2*r*r' - 4*d^2 - 4*ε := by
  have hde : d * (L*d + e) ≤ r * (L*r + e) :=
    mul_le_mul hdr (add_le_add_left (mul_le_mul_of_nonneg_left hdr hL) _)
      (add_nonneg (mul_nonneg hL hd) he) (hd.trans hdr)
  have hd2 : d^2 ≤ r^2 := by
    simpa only [sq] using (mul_self_le_mul_self hd hdr)
  rw [hr]
  linarith

/-- The length scale used for the boundary layer. -/
def fourthRoot (δ : ℝ) : ℝ := Real.sqrt (Real.sqrt δ)

theorem fourthRoot_pow {δ : ℝ} (hδ : 0 ≤ δ) : fourthRoot δ ^ 4 = δ := by
  rw [fourthRoot, show 4 = (2:ℕ) * 2 from rfl, pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hδ]

theorem fourthRoot_small :
    Tendsto fourthRoot (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [Function.comp_def, Real.sqrt_zero, show fourthRoot = (fun x => Real.sqrt (Real.sqrt x)) from rfl] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp h0))

/-- A time-integrated formulation of the fourth power estimate. Taking
a(s) to be the spatial L⁴ norm of z(s), the energy bound and the planar
interpolation inequality give δ ∫ a⁴ ≤ B. The resulting velocity term has
size O(δ^(3/4)) in L¹ time. -/
theorem integrated_fourth_power {a : ℝ → ℝ} {δ S B : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hS : 0 ≤ S)
    (hi : IntervalIntegrable a volume 0 S)
    (hj : IntervalIntegrable (fun s => a s ^ 4) volume 0 S)
    (hB : δ * (∫ s in (0:ℝ)..S, a s ^ 4) ≤ B) :
    (∫ s in (0:ℝ)..S, δ * (1 + a s)) ≤ fourthRoot δ ^ 3 * (2*S + B) := by
  let q := fourthRoot δ
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q ≤ 1 := Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr hδ1)
  have hq4 : q^4 = δ := fourthRoot_pow hδ
  have hA : ∀ x : ℝ, x ≤ 1 + x^4 := by
    intro x
    rcases le_total x 1 with hx|hx
    · exact hx.trans (le_add_of_nonneg_right (by positivity))
    · have h3 : 1 ≤ x^3 := one_le_pow₀ hx
      have hx0 : 0 ≤ x := zero_le_one.trans hx
      nlinarith [mul_le_mul_of_nonneg_left h3 hx0]
  have hcmp : ∀ s, δ * (1 + a s) ≤ q^3 * (2 + δ * (a s)^4) := by
    intro s
    calc
      _ = q^3 * (q + q * a s) := by rw [← hq4]; ring
      _ ≤ q^3 * (2 + δ * (a s)^4) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq 3)
        have ha := hA (q * a s)
        rw [mul_pow, hq4] at ha
        linarith
  have hm : (∫ s in (0:ℝ)..S, δ * (1 + a s)) ≤
      ∫ s in (0:ℝ)..S, q^3 * (2 + δ * a s ^ 4) :=
    intervalIntegral.integral_mono hS ((intervalIntegrable_const.add hi).const_mul δ)
      ((intervalIntegrable_const.add (hj.const_mul δ)).const_mul (q^3)) hcmp
  rw [intervalIntegral.integral_const_mul (q^3),
      intervalIntegral.integral_add (intervalIntegrable_const (c := (2:ℝ))) (hj.const_mul δ),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul δ (fun x => a x ^ 4), mul_comm S] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (add_le_add_right hB _) (pow_nonneg hq 3))

/-- The smallness hypothesis on the additive remainder in
'layer_drift_and_trace' follows from a fourth-power bound and the
exponential decay outside the layer. The function g need only satisfy
the indicated inequality almost everywhere. -/
theorem residual_limit {a g : ℝ → ℝ → ℝ} {S C B c M : ℝ}
    (hS : 0 ≤ S) (hC : 0 ≤ C) (hc : 0 < c)
    (hg : ∀ᶠ δ in 𝓝[>] 0, IntervalIntegrable (g δ) volume 0 S ∧
       0 ≤ᵐ[volume.restrict (Icc 0 S)] g δ)
    (ha : ∀ᶠ δ in 𝓝[>] 0, IntervalIntegrable (a δ) volume 0 S ∧
       IntervalIntegrable (fun s => a δ s ^ 4) volume 0 S ∧
       δ * (∫ s in (0:ℝ)..S, a δ s ^ 4) ≤ B)
    (hu : ∀ᶠ δ in 𝓝[>] 0, ∀ᵐ s ∂volume.restrict (Icc 0 S),
       g δ s ≤ C * (δ * (1 + a δ s)) + M * Real.exp (-c / Real.sqrt δ)) :
    Tendsto (fun δ => accumulated (g δ) S) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hx : Tendsto (fun δ : ℝ => Real.exp (-c / Real.sqrt δ)) (𝓝[>] 0) (𝓝 0) := by
    have hh := h0.mul (unscale_exponential hc)
    rw [zero_mul] at hh
    refine hh.congr' ?_
    filter_upwards [hp] with δ hδ
    exact mul_inv_cancel_left₀ hδ.ne' _
  have hlim : Tendsto (fun δ => C * (fourthRoot δ ^ 3 * (2*S+B)) +
      S * (M * Real.exp (-c / Real.sqrt δ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((((fourthRoot_small.pow 3).mul_const (2*S+B)).const_mul C).add
      ((hx.const_mul M).const_mul S))
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hg] with δ hδ
    exact intervalIntegral.integral_nonneg_of_ae_restrict hS hδ.2
  filter_upwards [hp, h0.eventually (gt_mem_nhds zero_lt_one), hg, ha, hu]
      with δ hδ hδ1 hgi hai hui
  have hi : IntervalIntegrable (fun s => C * (δ * (1 + a δ s))) volume 0 S :=
    ((intervalIntegrable_const.add hai.1).const_mul δ).const_mul C
  have hm := intervalIntegral.integral_mono_ae_restrict hS hgi.1
    (hi.add (intervalIntegrable_const (c := M * Real.exp (-c / Real.sqrt δ)))) hui
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul] at hm
  exact hm.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (integrated_fourth_power hδ.le hδ1.le hS hai.1 hai.2.1 hai.2.2) hC) _)

/-- A specialization using the actual fourth-root radius and the
fourth-power energy control. The initial vorticity and force enter the
constant B. The estimate at the last time is local in the width. -/
theorem compression_limit {a e g : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    {S C R B c M : ℝ}
    (hS : 0 ≤ S) (hC : 0 ≤ C) (hR : 0 < R) (hc : 0 < c)
    (h : ∀ᶠ δ in 𝓝[>] 0, LayerEstimate S C R (fourthRoot δ) (e δ) (g δ))
    (ha : ∀ᶠ δ in 𝓝[>] 0, IntervalIntegrable (a δ) volume 0 S ∧
       IntervalIntegrable (fun s => a δ s ^ 4) volume 0 S ∧
       δ * (∫ s in (0:ℝ)..S, a δ s ^ 4) ≤ B)
    (hu : ∀ᶠ δ in 𝓝[>] 0, ∀ᵐ s ∂volume.restrict (Icc 0 S),
       g δ s ≤ C * (δ * (1 + a δ s)) + M * Real.exp (-c / Real.sqrt δ))
    (ht : ∀ᶠ δ in 𝓝[>] 0, accumulated (e δ) S + fourthRoot δ < R →
      0 ≤ β δ ∧ β δ ≤ M * Real.exp (-c / Real.sqrt δ)) :
    Tendsto (fun δ => accumulated (e δ) S) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun δ => δ⁻¹ * β δ) (𝓝[>] 0) (𝓝 0) := by
  have hg : ∀ᶠ δ in 𝓝[>] 0, IntervalIntegrable (g δ) volume 0 S ∧
      0 ≤ᵐ[volume.restrict (Icc 0 S)] g δ := by
    filter_upwards [h] with δ hδ
    exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hδ.int_g, hδ.g_nonneg⟩
  exact layer_drift_and_trace hS hC hR hc fourthRoot_small
    (residual_limit hS hC hc hg ha hu) h ht

/-- Recovery of the transported bounded data in mean square, assuming
the parabolic comparison on each admissible path tube. Here w is the
terminal scalar error, E the integrated drift discrepancy. The tube size
may depend on the observation point and on the desired accuracy. Taking
the scale δ along a sequence allows a sequence-dependent exceptional set. -/
theorem bounded_scalar_recovery {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {l : Filter ι} [l.IsCountablyGenerated]
    {w : ι → X → ℝ} {δ E : ι → ℝ} {M : ℝ}
    (hδ : Tendsto δ l (𝓝[>] 0)) (hE : Tendsto E l (𝓝 0))
    (hw : ∀ᶠ n in l, AEStronglyMeasurable (w n) μ)
    (hM : ∀ᶠ n in l, ∀ᵐ x ∂μ, |w n x| ≤ M)
    (htube : ∀ᵐ x ∂μ, ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in l, E n < c → |w n x| ≤ η + M * Real.exp (-c / δ n)) :
    Tendsto (fun n => ∫ x, (w n x)^2 ∂μ) l (𝓝 0) := by
  have hpt : ∀ᵐ x ∂μ, Tendsto (fun n => w n x) l (𝓝 0) := by
    filter_upwards [htube] with x hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨c, hc, hu⟩ := hx (ε/2) (half_pos hε)
    have hlim : Tendsto (fun n => M * Real.exp (-c / δ n)) l (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp
        ((tendsto_inv_nhdsGT_zero.comp hδ).const_mul_atTop_of_neg
          (neg_lt_zero.mpr hc))).const_mul M
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using h
    filter_upwards [hu, hE.eventually (gt_mem_nhds hc),
      hlim.eventually (gt_mem_nhds (half_pos hε))] with n hn hEn hsmall
    rw [Real.dist_eq, sub_zero]
    exact (hn hEn).trans_lt ((add_lt_add_right hsmall _).trans_eq (add_halves ε))
  have hconv : Tendsto (fun n => ∫ x, (w n x)^2 ∂μ) l
      (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M^2)
    · filter_upwards [hw] with n hn
      exact hn.pow 2
    · filter_upwards [hM] with n hn
      filter_upwards [hn] with x hx
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hx _
    · exact integrable_const _
    · filter_upwards [hpt] with x hx
      simpa using hx.pow 2
  simpa using hconv

end LocalizedBoundary
