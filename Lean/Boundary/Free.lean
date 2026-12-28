module

public import Boundary.Main
public import Mathlib.MeasureTheory.Integral.Average

/-!
# The terminal interval with fixed forcing

We work with the two difference estimates of the appendix. On the second
half of a positive interval one can select a time of small enstrophy
difference. For strong initial data use the initial time itself and
compare with the unforced flow. Thus continuity of the free endpoint maps
is a consequence of the energy inequalities and individual continuity of
the unforced motion at zero. Existence of trajectories, the energy
inequalities and continuation of solutions remain analytic inputs.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary

open Set Filter MeasureTheory Spatial
open scoped Topology

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}
variable {ν T Δ τ C e : ℝ} {u₀ : H Ω} {F : ℝ → H Ω}

namespace Free

/-- After the spatial Ladyzhenskaya inequality the nonlinear term is
bounded by this product. Here d is the velocity difference and Z is
the square of the spatial L⁴ norm of the reference vorticity. -/
def mixed (d : ℝ → X Ω) (Z : ℝ → ℝ) (t : ℝ) : ℝ :=
  ‖val Ω (d t)‖ * ‖d t‖ * Z t

/-- Velocity stability in L² and in the time integral of H¹, and the
space-time L⁴ estimate for the reference vorticity. -/
structure Difference (J : Set ℝ) (C e : ℝ) (d : ℝ → X Ω) (Z : ℝ → ℝ) : Prop where
  constant : 0 ≤ C
  error : 0 ≤ e
  velocity : ∀ᵐ t ∂volume.restrict J, ‖val Ω (d t)‖^2 ≤ C * e
  d_int : IntegrableOn (fun t => ‖d t‖^2) J
  d_energy : (∫ t in J, ‖d t‖^2) ≤ C * e
  Z_int : IntegrableOn (fun t => (Z t)^2) J
  Z_energy : (∫ t in J, (Z t)^2) ≤ C
  product_int : IntegrableOn (mixed d Z) J

variable {J : Set ℝ} {d : ℝ → X Ω} {Z : ℝ → ℝ}

omit spatialPair in
/-- Twice Young's inequality absorbs the product into the known estimates. -/
theorem Difference.mixed_le (h : Difference J C e d Z) :
    (∫ t in J, mixed d Z t) ≤ (C + C^2) * e := by
  have hz := Integrable.const_mul h.Z_int (C*e)
  have hbound : mixed d Z ≤ᵐ[volume.restrict J] fun t => ‖d t‖^2 + C*e*(Z t)^2 := by
    filter_upwards [h.velocity] with t ht
    rw [mixed]
    nlinarith [sq_nonneg (‖d t‖ - ‖val Ω (d t)‖ * Z t),
      sq_nonneg ‖d t‖, sq_nonneg (‖val Ω (d t)‖ * Z t),
      mul_le_mul_of_nonneg_right ht (sq_nonneg (Z t))]
  have hi := integral_mono_ae h.product_int (Integrable.add h.d_int hz) hbound
  simp only [Pi.add_apply] at hi
  rw [integral_add h.d_int hz, integral_const_mul] at hi
  exact hi.trans ((add_le_add h.d_energy
    (mul_le_mul_of_nonneg_left h.Z_energy (mul_nonneg h.constant h.error))).trans_eq (by ring))

omit spatialPair in
/-- The intermediate time is chosen separately for each pair of velocities. -/
theorem Difference.intermediate {a b : ℝ} (h : Difference (Ioo a b) C e d Z)
    (hab : a < b) :
    ∃ t ∈ Ioo a b, ‖d t‖^2 ≤ (b-a)⁻¹ * (C*e) := by
  have hpos := sub_pos.mpr hab
  have hz : volume (Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo, ENNReal.ofReal_ne_zero_iff]
    exact hpos
  have hf : volume (Ioo a b) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  obtain ⟨t,ht,he⟩ := exists_le_setAverage hz hf h.d_int
  rw [setAverage_eq, Real.volume_real_Ioo, max_eq_left hpos.le, smul_eq_mul] at he
  exact ⟨t,ht,he.trans (mul_le_mul_of_nonneg_left h.d_energy (inv_nonneg.mpr hpos.le))⟩

/-- A scalar difference estimate started at any time in the second half.
The nonnegative integral on the whole second half dominates all its
subintervals, which removes a dependence on the chosen starting time. -/
def FromEnergy (τ C e : ℝ) (w : X Ω) : Prop :=
  ∃ (d : ℝ → X Ω) (Z : ℝ → ℝ), Difference (Ioo (τ/2) τ) C e d Z ∧
    ∀ t ∈ Ioo (τ/2) τ, ‖curl Ω w‖^2 ≤ ‖curl Ω (d t)‖^2 +
      C * (∫ s in Ioo (τ/2) τ, mixed d Z s)

/-- A scalar difference estimate started from strong data. The error e
allows for the L² norm squared of the force on the last time interval. -/
def FromStrong (τ C e : ℝ) (v w : X Ω) : Prop :=
  ∃ (d : ℝ → X Ω) (Z : ℝ → ℝ), Difference (Ioo 0 τ) C e d Z ∧
    ‖curl Ω w‖^2 ≤ ‖curl Ω v‖^2 + C * (e + ∫ s in Ioo 0 τ, mixed d Z s)

omit spatialPair in
theorem curl_sq_le (x : X Ω) : ‖curl Ω x‖^2 ≤ ‖curl Ω‖^2 * ‖x‖^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((curl Ω).le_opNorm x) 2

omit spatialPair in
theorem FromEnergy.enstrophy {w : X Ω} (h : FromEnergy τ C e w) (hτ : 0 < τ) :
    ‖curl Ω w‖^2 ≤ (‖curl Ω‖^2 * (τ - τ/2)⁻¹ * C + C*(C+C^2)) * e := by
  obtain ⟨d,Z,h,hζ⟩ := h
  obtain ⟨t,ht,he⟩ := h.intermediate (half_lt_self hτ)
  have hcurl := (curl_sq_le (d t)).trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  exact (hζ t ht).trans ((add_le_add hcurl
    (mul_le_mul_of_nonneg_left h.mixed_le h.constant)).trans_eq (by ring))

omit spatialPair in
theorem FromStrong.enstrophy {v w : X Ω} (h : FromStrong τ C e v w) (hv : ‖v‖^2 ≤ e) :
    ‖curl Ω w‖^2 ≤ (‖curl Ω‖^2 + C * (1+C+C^2)) * e := by
  obtain ⟨d,Z,h,hζ⟩ := h
  have hcurl := (curl_sq_le v).trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
  exact hζ.trans ((add_le_add hcurl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl h.mixed_le) h.constant)).trans_eq (by ring))

omit spatialPair in
theorem recover_bound (hc : Function.Bijective (curl Ω)) (w : X Ω)
    (h : ‖curl Ω w‖^2 ≤ e) :
    ‖w‖ ≤ ‖(reconstruction hc).toContinuousLinearMap‖ * Real.sqrt e := by
  have hK := (reconstruction hc).toContinuousLinearMap.le_opNorm (curl Ω w)
  change ‖reconstruction hc (curl Ω w)‖ ≤ _ at hK
  rw [reconstruction_curl] at hK
  exact hK.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h) (norm_nonneg (reconstruction hc).toContinuousLinearMap))

/-- Strong initial fields as elements of the tangent energy space. -/
def tangent (x : X Ω) : Solenoidal Ω := ⟨val Ω x, val_mem Ω x⟩

/-- Free flow starting at time T-τ. The force is shared for the energy
comparison. For shrinking intervals the reference starts at the single
fixed datum x with no force. -/
def Stability (T Δ : ℝ) (F : ℝ → H Ω) (S : ℝ → Solenoidal Ω → X Ω) : Prop :=
  (∀ τ ∈ Ioo 0 Δ, ∀ x : Solenoidal Ω, ∃ C : ℝ, ∀ y ∈ Metric.ball x 1,
    FromEnergy τ C (‖y-x‖^2) (S τ y - S τ x)) ∧
  (∀ x : X Ω, ∃ (Q : ℝ → X Ω) (C : ℝ), Tendsto Q (𝓝[>] 0) (𝓝 x) ∧
    ∀ τ ∈ Ioo 0 Δ, ∀ y ∈ Metric.ball x 1,
      FromStrong τ C (‖y-x‖^2 + ∫ t in T-τ..T, ‖F t‖^2)
        (y-x) (S τ (tangent y) - Q τ))

variable {S : ℝ → Solenoidal Ω → X Ω}

omit spatialPair in
theorem Stability.continuous (h : Stability T Δ F S) (hc : Function.Bijective (curl Ω))
    (hτ : τ ∈ Ioo 0 Δ) : Continuous (S τ) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨C,hC⟩ := h.1 τ hτ x
  let A := ‖curl Ω‖^2 * (τ - τ/2)⁻¹ * C + C*(C+C^2)
  have hlim : Tendsto (fun y => A * ‖y-x‖^2) (𝓝 x) (𝓝 0) := by
    have hi : Continuous (fun y => A * ‖y-x‖^2) :=
      continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
    simpa using hi.tendsto x
  have hupper := hlim.sqrt.const_mul ‖(reconstruction hc).toContinuousLinearMap‖
  rw [Real.sqrt_zero, mul_zero] at hupper
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun y => norm_nonneg _)) ?_ hupper
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  exact recover_bound hc _ ((hC y hy).enstrophy hτ.1)


omit spatialPair in
/-- A right limit may be used in a two-sided neighborhood by setting
the function equal to its limit at all nonpositive arguments. -/
theorem extend_limit {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y} {y : Y}
    (h : Tendsto f (𝓝[>] 0) (𝓝 y)) :
    Tendsto (fun t => if t ≤ 0 then y else f t) (𝓝 (0 : ℝ)) (𝓝 y) := by
  intro U hu
  have hf : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ U := h hu
  change ∀ᶠ t in 𝓝 (0:ℝ), (if t ≤ 0 then y else f t) ∈ U
  filter_upwards [eventually_nhdsWithin_iff.mp hf] with t ht
  split_ifs with hm
  · exact mem_of_mem_nhds hu
  · exact ht (lt_of_not_ge hm)

/-- A shrinking positive interval, with the body force acting up to T. -/
def tailEnergy (T : ℝ) (F : ℝ → H Ω) (τ : ℝ) :=
  if τ ≤ 0 then 0 else ∫ t in T-τ..T, ‖F t‖^2

omit spatialPair in
theorem tailEnergy_small (hT : 0 < T) (hF : MemLp F 2 (volume.restrict (Icc 0 T))) :
    Tendsto (tailEnergy T F) (𝓝 (0:ℝ)) (𝓝 0) := by
  apply extend_limit (f := fun τ : ℝ => ∫ t in T-τ..T, ‖F t‖^2)
  simpa only [mul_one] using compressed_force_integral zero_le_one hT le_rfl hF

omit spatialPair in
theorem tailEnergy_nonneg (hτ : 0 < τ) (T : ℝ) (F : ℝ → H Ω) :
    0 ≤ tailEnergy T F τ := by
  rw [tailEnergy, ite_eq_right (not_le.mpr hτ)]
  exact intervalIntegral.integral_nonneg (sub_le_self T hτ.le) (fun _ _ => sq_nonneg _)

omit spatialPair in
/-- Uniform strong stability on a ball follows by comparing every moving
datum with the single unforced trajectory from the center. -/
theorem Stability.short (h : Stability T Δ F S) (hc : Function.Bijective (curl Ω))
    (hΔ : 0 < Δ) (hT : Δ < T) (hF : MemLp F 2 (volume.restrict (Icc 0 T))) (x : X Ω) :
    ContinuousAt (fun p : ℝ × X Ω => if p.1 ≤ 0 then p.2 else S p.1 (tangent p.2))
      (0, x) := by
  obtain ⟨Q,C,hQ,hC⟩ := h.2 x
  let A := ‖curl Ω‖^2 + C * (1+C+C^2)
  let K := ‖(reconstruction hc).toContinuousLinearMap‖
  let u := fun p : ℝ × X Ω =>
    K * Real.sqrt (A * (‖p.2-x‖^2 + tailEnergy T F p.1))
  have ht : Tendsto Prod.fst (𝓝 ((0 : ℝ),x)) (𝓝 0) := continuousAt_fst.tendsto
  have hy : Tendsto Prod.snd (𝓝 ((0 : ℝ),x)) (𝓝 x) := continuousAt_snd.tendsto
  have he : Tendsto (fun p : ℝ × X Ω => ‖p.2-x‖^2 + tailEnergy T F p.1)
      (𝓝 (0,x)) (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
      Function.comp_def] using
      (((hy.sub_const x).norm.pow 2).add ((tailEnergy_small (hΔ.trans hT) hF).comp ht))
  have hu : Tendsto u (𝓝 (0,x)) (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero] using (he.const_mul A).sqrt.const_mul K
  have hq := (extend_limit hQ).comp ht
  change Tendsto _ _ (𝓝 (if (0 : ℝ) ≤ 0 then x else S 0 (tangent x)))
  rw [ite_eq_left le_rfl, Metric.tendsto_nhds]
  intro ε hε
  have hhalf := half_pos hε
  filter_upwards [hy.eventually (Metric.ball_mem_nhds x zero_lt_one),
    ht.eventually (gt_mem_nhds hΔ), Metric.tendsto_nhds.mp hy ε hε,
    Metric.tendsto_nhds.mp hq (ε/2) hhalf, hu.eventually (gt_mem_nhds hhalf)]
    with p hp hτ hex hqx hux
  split_ifs with hn
  · exact hex
  · have ht' : 0 < p.1 := lt_of_not_ge hn
    change dist (if p.1 ≤ 0 then x else Q p.1) x < ε / 2 at hqx
    rw [ite_eq_right hn] at hqx
    have hf := hC p.1 ⟨ht',hτ⟩ p.2 hp
    have hnneg := tailEnergy_nonneg ht' T F
    rw [tailEnergy, ite_eq_right hn] at hnneg
    have hb : dist (S p.1 (tangent p.2)) (Q p.1) ≤ u p := by
      rw [dist_eq_norm]
      simp only [u, tailEnergy, ite_eq_right hn]
      exact recover_bound hc _ (hf.enstrophy (le_add_of_nonneg_right hnneg))
    exact (dist_triangle _ (Q p.1) _).trans_lt
      ((add_lt_add (hb.trans_lt hux) hqx).trans_eq (add_halves ε))

end Free

/-- Solvability, difference estimates and gluing on the strong tangent
data actually produced by the end of a controlled interval. No extension
or smoothing map on an ambient nontangent space is supplied here. -/
def FreeData (c : Chart Ω Γ) (ν T Δ : ℝ) (u₀ : H Ω) (F : ℝ → H Ω) : Prop :=
  ∃ S : ℝ → Solenoidal Ω → X Ω, Free.Stability T Δ F S ∧
    ∀ τ ∈ Ioo 0 Δ, ∀ α β, Control T Δ α → Control T Δ β →
      tsupport α ⊆ Iic (T-τ) → tsupport β ⊆ Iic (T-τ) →
      ∀ z : X Ω, Endpoint c ν (T-τ) u₀ F α β (val Ω z) →
        Endpoint c ν T u₀ F α β (val Ω (S τ (Free.tangent z)))

theorem FreeData.continuation (d : FreeData c ν T Δ u₀ F)
    (hΔ : 0 < Δ) (hT : Δ < T) (hc : Function.Bijective (curl Ω))
    (hF : MemLp F 2 (volume.restrict (Icc 0 T))) :
    ∃ free, Continuation c ν T Δ u₀ F free := by
  obtain ⟨S,hs,hjoin⟩ := d
  let P := (Solenoidal Ω).orthogonalProjectionOnto
  have hid (x : X Ω) : P (val Ω x) = Free.tangent x :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (Free.tangent x)
  refine ⟨fun τ y => S τ (P y), ?_, ?_, ?_⟩
  · intro τ hτ
    exact (hs.continuous hc hτ).comp P.continuous
  · intro x
    simp only [hid]
    exact hs.short hc hΔ hT hF x
  · intro τ hτ α β hα hβ h₁ h₂ y hy
    have left {γ : ℝ → ℝ} (hg : Control T Δ γ) (h : tsupport γ ⊆ Iic (T-τ)) :
        γ (T-τ) = 0 :=
      signal_at_exit hg.smooth.continuous
        (show tsupport γ ⊆ Icc (T-Δ) (T-τ) from fun _ hx => ⟨(hg.support hx).1.le,h hx⟩)
    obtain ⟨z, rfl⟩ := hy.strong (sub_pos.mpr (hτ.2.trans hT)) (left hα h₁) (left hβ h₂)
    rw [hid]
    exact hjoin τ hτ α β hα hβ h₁ h₂ z hy

end LocalizedBoundary
