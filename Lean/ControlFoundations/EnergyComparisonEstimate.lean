module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.EnergyMovingTest

/-!
# Relative energy with an integrable force

Combine the two energy identities with the moving test. Control of the
cross term only needs one side of its derivative, and the pointwise
spatial estimate only needs to hold where the weak solution belongs to H¹.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.EnergyComparison

open Set Filter MeasureTheory Registry

set_option maxHeartbeats 900000

variable {T ν t : ℝ} {u v f g : ℝ → L2} {x y : L2}

private def production (ν : ℝ) (f u : ℝ → L2) (s : ℝ) : ℝ :=
  pairing (f s) (u s) - ν * dissipation (u s)

private theorem production_integrable (hu : Solution ν T x f u) :
    IntegrableOn (production ν f u) (Icc 0 T) :=
  hu.power_integrable.sub (hu.dissipation_integrable.const_mul ν)

private theorem energy_increment (hu : Solution ν T x f u) (ht : t ∈ Icc 0 T) :
    ‖u t‖ ^ 2 - ‖u 0‖ ^ 2 = 2 * ∫ s in (0:ℝ)..t, production ν f u s := by
  unfold production
  rw [hu.initial, intervalIntegral.integral_sub (prefix_integrable hu.power_integrable ht)
    (prefix_integrable (hu.dissipation_integrable.const_mul ν) ht),
    intervalIntegral.integral_const_mul]
  linarith only [hu.balance t ht]

private def cross (u v f : ℝ → L2) (r : ℝ) : ℝ :=
  -2 * (pairing (u r) (v r) - ∫ s in (0:ℝ)..r, pairing (f s) (v s))

private def input (ν : ℝ) (u v f g : ℝ → L2) (s : ℝ) : ℝ :=
  2 * (production ν f u s + production ν g v s - pairing (f s) (v s))

private theorem relative_increment (hu : Solution ν T x f u) (hv : Solution ν T y g v)
    (hi : IntegrableOn (fun s => pairing (f s) (v s)) (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    ‖u t - v t‖ ^ 2 - ‖u 0 - v 0‖ ^ 2 =
      cross u v f t - cross u v f 0 + ∫ s in (0:ℝ)..t, input ν u v f g s := by
  have hu' := prefix_integrable (production_integrable hu) ht
  have hv' := prefix_integrable (production_integrable hv) ht
  unfold cross input
  rw [intervalIntegral.integral_same, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hu'.add hv') (prefix_integrable hi ht),
    intervalIntegral.integral_add hu' hv',
    norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]
  simp only [RCLike.re_to_complex, pairing]
  linarith only [energy_increment hu ht, energy_increment hv ht]

/-- Relative energy comparison from a moving test derivative and the spatial
estimate. The input is in L², and need not have pointwise time regularity. -/
theorem relative_gronwall (hu : Solution ν T x f u) (hv : Solution ν T y g v)
    (hi : IntegrableOn (fun s => pairing (f s) (v s)) (Icc 0 T))
    (hF : IntegrableOn (fun s => ‖f s - g s‖ ^ 2) (Icc 0 T))
    {A D : ℝ → ℝ} (hA : ContinuousOn A (Icc 0 T)) (hn : ∀ s, 0 ≤ A s)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt
      (fun r => pairing (u r) (v r) - ∫ z in (0:ℝ)..r, pairing (f z) (v z))
      (D s - pairing (f s) (v s)) s)
    (hpoint : ∀ s ∈ Ioo 0 T, MemHs 1 (u s) →
      2 * (pairing (f s) (u s) - ν * dissipation (u s) +
        pairing (g s) (v s) - ν * dissipation (v s) - D s) ≤
      A s * ‖u s - v s‖ ^ 2 + ‖f s - g s‖ ^ 2)
    (ht : t ∈ Icc 0 T) :
    ‖u t - v t‖ ^ 2 ≤ Real.exp (∫ s in (0:ℝ)..T, A s) *
      (‖x - y‖ ^ 2 + ∫ s in (0:ℝ)..T, ‖f s - g s‖ ^ 2) := by
  have hT := ht.1.trans ht.2
  have he : ContinuousOn (fun s => ‖u s - v s‖ ^ 2) (Icc 0 T) :=
    (hu.continuous.sub hv.continuous).norm.pow 2
  rw [← hu.initial, ← hv.initial]
  refine integral_gronwall he (sq_nonneg _) hA hn hF (fun _ => sq_nonneg _) ?_ ht
  intro r hr
  let B := fun s => A s * ‖u s - v s‖ ^ 2 + ‖f s - g s‖ ^ 2
  have hB : IntegrableOn B (Icc 0 T) :=
    ((hA.mul he).integrableOn_compact isCompact_Icc).add hF
  have hI : IntegrableOn (input ν u v f g) (Icc 0 T) :=
    (((production_integrable hu).add (production_integrable hv)).sub hi).const_mul 2
  have hc : ContinuousOn (cross u v f) (Icc 0 T) := by
    have hp : ContinuousOn (fun s => pairing (u s) (v s)) (Icc 0 T) :=
      Complex.continuous_re.comp_continuousOn (hu.continuous.inner (𝕜 := ℂ) hv.continuous)
    exact continuousOn_const.mul (hp.sub (prefix_continuous hT hi))
  have ho : ∀ᵐ s ∂volume.restrict (Icc (0:ℝ) T), s ∈ Ioo 0 T := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have h := sub_le_integral_ae hc (g' := fun s => -2 * (D s - pairing (f s) (v s)))
    (fun s hs => (hd s hs).const_mul (-2)) (hB.sub hI) (by
      filter_upwards [ho, hu.energy_class.2.1] with s hs hreg
      simp only [Pi.sub_apply, B, input, production]
      linarith only [hpoint s hs hreg]) hr
  simp only [Pi.sub_apply] at h
  rw [intervalIntegral.integral_sub (prefix_integrable hB hr) (prefix_integrable hI hr)] at h
  change ‖u r - v r‖ ^ 2 ≤ ‖u 0 - v 0‖ ^ 2 + ∫ s in (0:ℝ)..r, B s
  linarith only [h, relative_increment hu hv hi hr]

end ControlFoundations.EnergyComparison
