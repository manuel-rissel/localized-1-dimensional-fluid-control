module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.Viscous

/-!
# Nonautonomous affine linearization by vanishing viscosity

Extract a perturbation from a true smooth Navier–Stokes trajectory on the
shrinking physical interval. The Euler equation cancels the singular term.
The remaining nonlinear drift carries a small prefactor. An energy bound at
all orders and a linear difference estimate give a Cauchy family.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing.Coast

open Set Filter FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalQuadratic CoreTransportSobolev ViscousProfiles PhysicalScaling
open HigherEnergyEvolution HigherEnergyForcing DerivativeEnergyNorm
open PhysicalDriftLipschitz PhysicalPulseBounds PhysicalHydrodynamicRemainder
open PeriodicSobolev BoundedDerivative SobolevLens SmoothSobolev
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

variable {ν h δ : ℝ} {Y V : ℝ → SmoothField} {u : SmoothField}

def approximation (D : SmoothFreeEvolution.Data ν) (Y : ℝ → SmoothField)
    (u : SmoothField) (δ : ℝ) : ℝ → SmoothField :=
  remainder Y (D.curve (δ⁻¹ • Y 0 + u)) δ

theorem approximation_initial (D : SmoothFreeEvolution.Data ν)
    (Y : ℝ → SmoothField) (u : SmoothField) (δ : ℝ) :
    approximation D Y u δ 0 = u := by
  rw [approximation,remainder,mul_zero,D.initial,add_sub_cancel_left]

theorem approximation_viscous (D : SmoothFreeEvolution.Data ν) (hY : Euler h Y)
    (hh : 0 < h) (hu : u ∈ solenoidalFields) (hδ : 0 < δ) :
    Viscous ν h δ Y (approximation D Y u δ) := by
  let w := δ⁻¹ • Y 0 + u
  have hw : w ∈ solenoidalFields := solenoidalFields.add_mem
    (solenoidalFields.smul_mem _ (hY.sol 0 (left_mem_Icc.mpr hh.le))) hu
  refine ⟨fun t ht => solenoidalFields.sub_mem (D.divergence w hw (δ*t))
    (solenoidalFields.smul_mem _ (hY.sol _ ht)),?_⟩
  intro n t ht
  have hd := D.hasDerivAt w hw n (δ*t) (mul_nonneg hδ.le ht.1)
  have hv := remainder_hasDerivAt n Y (D.curve w) δ t _ _ (hY.deriv n t ht) hd
  have he := perturbationResidual_eq_zero n Y (D.curve w) hδ.ne' ν t _ _ 0
    ((-ν) • viscousSobolev n (Y t) (smooth _) (periodic _)) (hY.deriv n t ht) hd
    (by unfold navierStokesResidual SmoothFreeEvolution.rhs; module)
    (by unfold scaledAuxiliaryForce; module)
  let z := approximation D Y u δ t
  let r := δ • SmoothFreeEvolution.rhs n ν (D.curve w (δ*t)) -
    δ⁻¹ • (-selfConvection n (Y t) (smooth _) (periodic _))
  change r + projectedMixed n (Y t) z (smooth _) (smooth _) (periodic _) (periodic _) +
    δ • (ν • viscousSobolev n z (smooth _) (periodic _)) +
    δ • selfConvection n z (smooth _) (periodic _) -
    (-ν) • viscousSobolev n (Y t) (smooth _) (periodic _) = 0 at he
  have hr : (-ν) • viscousSobolev n (Y t) (smooth _) (periodic _) -
      projectedMixed n (Y t) z (smooth _) (smooth _) (periodic _) (periodic _) +
      δ • SmoothFreeEvolution.rhs n ν z = r := by
    unfold SmoothFreeEvolution.rhs
    rw [neg_smul ν,neg_smul,smul_sub,smul_neg]
    rw [neg_smul ν] at he
    linear_combination (norm := abel) -he
  rw [hr]
  exact hv

private theorem scaled_time (hh : 0 < h) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    h*t ∈ Icc (0:ℝ) h :=
  ⟨mul_nonneg hh.le ht.1,mul_le_of_le_one_right hh.le ht.2⟩

theorem Viscous.stretch (hV : Viscous ν h δ Y V) (hh : 0 < h) :
    Viscous ν 1 (h*δ) (fun t => h • Y (h*t)) (fun t => V (h*t)) := by
  refine ⟨fun _ ht => hV.sol _ (scaled_time hh ht),?_⟩
  intro n t ht
  have hd := (hV.deriv n _ (scaled_time hh ht)).scomp t
    (show HasDerivAt (fun t : ℝ => h*t) h t by
      simpa only [mul_one,id_eq] using (hasDerivAt_id t).const_mul h)
  have hv : viscousSobolev n (h • Y (h*t) : SmoothField) (smooth _) (periodic _) =
      h • viscousSobolev n (Y (h*t)) (smooth _) (periodic _) :=
    viscousSobolev_smul n _ (smooth _) (periodic _) _
  have hm : projectedMixed n (h • Y (h*t) : SmoothField) (V (h*t))
      (smooth _) (smooth _) (periodic _) (periodic _) =
      h • projectedMixed n (Y (h*t)) (V (h*t)) (smooth _) (smooth _) (periodic _) (periodic _) :=
    MixedLinearity.projectedMixed_smul_left n _ _ (smooth _) (smooth _) (periodic _) (periodic _) _
  rw [hv,hm,smul_comm (-ν) h,← smul_smul,← smul_sub,← smul_add]
  exact hd

private theorem stokes_le (n : ℕ) {D : ℝ} {y : SmoothField} (hν : 0 ≤ ν)
    (hy : ‖realize (n+3) y‖ ≤ D) :
    ‖(-ν) • viscousSobolev n y (smooth _) (periodic _)‖ ≤
      ν * (viscousConstant * D) := by
  rw [norm_smul,norm_neg,Real.norm_eq_abs,abs_of_nonneg hν]
  apply mul_le_mul_of_nonneg_left _ hν
  exact (stokes_norm_le n y).trans
    (mul_le_mul_of_nonneg_left
      ((PhysicalFreeBounds.realize_norm_mono (Nat.le_succ (n+2)) y).trans hy)
      viscousConstant_nonneg)

theorem Viscous.unit_bound (hV : Viscous ν 1 δ Y V)
    (hY : ∀ t ∈ Icc (0:ℝ) 1, Y t ∈ solenoidalFields)
    (n : ℕ) (hn : 4 ≤ n) (hν : 0 ≤ ν) (hδ : 0 ≤ δ)
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hinit : ‖realize n (V 0)‖ ≤ M)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖realize (n+3) (Y t)‖ ≤ B)
    (hsmall : δ ≤ smallParameterThreshold n B (ν * (viscousConstant * B)) M) :
    ∀ t ∈ Icc (0:ℝ) 1,
      ‖realize n (V t)‖ ≤ uniformHighBound n B (ν * (viscousConstant * B)) M := by
  let g := fun t => (-ν) • viscousSobolev n (Y t) (smooth _) (periodic _)
  let d := fun t => g t -
    projectedMixed n (Y t) (V t) (smooth _) (smooth _) (periodic _) (periodic _) +
    δ • SmoothFreeEvolution.rhs n ν (V t)
  apply IntervalHydrodynamicLimit.physical_high_norm_le_of_forced_sobolev_equation n hn
    (fun t => (Y t : (ℝ × ℝ) → ℝ × ℝ)) (fun t => (V t : (ℝ × ℝ) → ℝ × ℝ))
    (fun _ => smooth _) (fun _ => smooth _) (fun _ => periodic _) (fun _ => periodic _)
    hY hV.sol d g hB hM hδ hν hsmall (fun _ ht => hb _ ⟨ht.1,ht.2.le⟩)
    (hV.deriv n) hinit
  · intro t _
    unfold d SmoothFreeEvolution.rhs
    module
  · intro t ht
    exact stokes_le n hν (hb t ⟨ht.1,ht.2.le⟩)

/-- A bound independent of the perturbation parameter for all sufficiently
small values. We rescale time once onto the unit interval. -/
theorem eventual_bound (hν : 0 ≤ ν) (hh : 0 < h) (hY : Background h Y)
    (u : SmoothField) (V : ℕ → ℝ → SmoothField) (hi : ∀ k, V k 0 = u)
    (hv : ∀ k : ℕ, Viscous ν h ((k:ℝ)+1)⁻¹ Y (V k))
    (n : ℕ) (hn : 4 ≤ n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in atTop, ∀ t ∈ Icc (0:ℝ) h, ‖realize n (V k t)‖ ≤ M := by
  have hy : ContinuousOn (fun t => realize (n+3) (Y t)) (Icc (0:ℝ) h) :=
    hY.cont _
  obtain ⟨A,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  have hA : 0 ≤ A := (norm_nonneg _).trans (ha 0 (left_mem_Icc.mpr hh.le))
  let B := h*A
  let F := ν * (viscousConstant * B)
  let M := ‖realize n u‖
  have hB : 0 ≤ B := mul_nonneg hh.le hA
  have hb (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      ‖realize (n+3) (h • Y (h*s))‖ ≤ B := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (ha _ (scaled_time hh hs)) hh.le
  have ht : Tendsto (fun k : ℕ => h*((k:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div,mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul h
  refine ⟨_,uniformHighBound_nonneg n B F M,?_⟩
  filter_upwards [ht.eventually (Iio_mem_nhds (smallParameterThreshold_pos n B F M))]
    with k hk
  intro t ht'
  have hunit : t/h ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht'.1 hh.le,(div_le_one hh).mpr ht'.2⟩
  have H := ((hv k).stretch hh).unit_bound
    (fun s hs => solenoidalFields.smul_mem _ (hY.sol _ (scaled_time hh hs))) n hn
    hν (by positivity) hB (norm_nonneg (realize n u)) (by rw [mul_zero,hi])
    hb (le_of_lt hk) _ hunit
  rwa [mul_div_cancel₀ _ hh.ne'] at H

/-- The finitely many larger parameters are covered by compactness. -/
theorem all_bounds (hν : 0 ≤ ν) (hh : 0 < h) (hY : Background h Y)
    (u : SmoothField) (V : ℕ → ℝ → SmoothField) (hi : ∀ k, V k 0 = u)
    (hv : ∀ k : ℕ, Viscous ν h ((k:ℝ)+1)⁻¹ Y (V k))
    (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k t, t ∈ Icc (0:ℝ) h → ‖realize n (V k t)‖ ≤ M := by
  obtain ⟨M,hM,he⟩ := eventual_bound hν hh hY u V hi hv (n+4) (by omega)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have hc (k : ℕ) : ContinuousOn (fun t => realize n (V k t)) (Icc (0:ℝ) h) :=
    fun t ht => ((hv k).deriv _ _ ht).continuousAt.continuousWithinAt
  choose B hb using fun k => isCompact_Icc.exists_bound_of_continuousOn (hc k)
  obtain ⟨L,hL⟩ := ((Finset.range N).image B).exists_le
  refine ⟨max M L,hM.trans (le_max_left _ _),?_⟩
  intro k t ht
  rcases le_or_gt N k with hk | hk
  · exact (PhysicalFreeBounds.realize_norm_mono (Nat.le_add_right n 4) _).trans
      ((hN k hk t ht).trans (le_max_left _ _))
  · exact (hb k t ht).trans
      ((hL _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk))).trans (le_max_right _ _))

end ControlFoundations.ScalarForcing.Coast
