module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalScaling
public import FlowAnalysis.ScaledEstimates
public import FlowAnalysis.QuadraticAvailability
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Shifted free pulses for the actual physical differential operators

The amplitude is sigma^{-1}, the physical time scale is sigma^2, and the
remainder is an actual smooth periodic field. The exact rescaling uses the
actual negative Laplacian, projected convection, and Sobolev time derivative.
The endpoint estimate is then a mean-value estimate for the genuine error
curve. Existence and uniform high-order estimates of a free solution are
separate requirements; they are not asserted by these identities.
-/

noncomputable section

namespace FlowAnalysis.ShiftedPhysicalScaling

open Filter Set
open scoped Topology
open TorusFourier TorusSobolev TorusSmooth SmoothSobolev SobolevLens
open PhysicalStress Periodization CoreTransportSobolev MixedLinearity
open PhysicalQuadratic ViscousProfiles PhysicalScaling

abbrev Plane := ℝ × ℝ

/-- The small terms left after extracting the leading quadratic diagonal. -/
def shiftedResidual (m : ℕ) (ζ w : Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hζp : ∀ p n, ζ (p + shift 1 n) = ζ p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p) (σ ν : ℝ) : Sobolev (m : ℝ) :=
  σ • projectedMixed m ζ w hζ hw hζp hwp +
    σ ^ 2 • (ν • viscousSobolev m w hw hwp + selfConvection m w hw hwp) +
    σ • (ν • viscousSobolev m ζ hζ hζp)

/-- Exact shifted-pulse rescaling before any solution or estimate is assumed. -/
theorem physical_shifted_residual (m : ℕ) (ζ w : Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hζp : ∀ p n, ζ (p + shift 1 n) = ζ p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p)
    (wdot : Sobolev (m : ℝ)) (σ ν : ℝ) (hσ : σ ≠ 0) :
    σ ^ 2 • navierStokesResidual m (scaledField σ⁻¹ ζ w)
      (scaledField_contDiff hζ hw σ⁻¹) (scaledField_periodic hζp hwp σ⁻¹)
      ((σ ^ 2)⁻¹ • wdot) 0 ν =
      wdot + selfConvection m ζ hζ hζp + shiftedResidual m ζ w hζ hw hζp hwp σ ν := by
  unfold navierStokesResidual shiftedResidual
  rw [viscousSobolev_scaledField m ζ w hζ hw hζp hwp σ⁻¹,
    selfConvection_scaledField m ζ w hζ hw hζp hwp σ⁻¹]
  have h₁ : σ ^ 2 * σ⁻¹ = σ := by field_simp
  have h₂ : σ ^ 2 * (σ⁻¹) ^ 2 = 1 := by field_simp
  have h₃ : σ ^ 2 * (ν * σ⁻¹) = σ * ν := by field_simp
  simp only [sub_zero, smul_add, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hσ),
    one_smul, h₁, h₂, h₃]
  module

def shiftedField (ζ : Plane → Plane) (w : ℝ → Plane → Plane) (σ t : ℝ) :
    Plane → Plane := scaledField σ⁻¹ ζ (w (t / σ ^ 2))

theorem shiftedField_contDiff {ζ : Plane → Plane} {w : ℝ → Plane → Plane}
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t)) (σ t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftedField ζ w σ t) :=
  scaledField_contDiff hζ (hw (t / σ ^ 2)) σ⁻¹

theorem shiftedField_periodic {ζ : Plane → Plane} {w : ℝ → Plane → Plane}
    (hζp : ∀ p n, ζ (p + shift 1 n) = ζ p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p) (σ t : ℝ) (p : Plane) (n : Lattice) :
    shiftedField ζ w σ t (p + shift 1 n) = shiftedField ζ w σ t p :=
  scaledField_periodic hζp (hwp (t / σ ^ 2)) σ⁻¹ p n

def shiftedSobolev (m : ℕ) (ζ : Plane → Plane) (w : ℝ → Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hζp : ∀ p n, ζ (p + shift 1 n) = ζ p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p) (σ t : ℝ) : Sobolev (m : ℝ) :=
  planarSobolev m (shiftedField ζ w σ t) (shiftedField_contDiff hζ hw σ t)
    (shiftedField_periodic hζp hwp σ t)

theorem shiftedSobolev_eq (m : ℕ) (ζ : Plane → Plane) (w : ℝ → Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hζp : ∀ p n, ζ (p + shift 1 n) = ζ p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p) (σ t : ℝ) :
    shiftedSobolev m ζ w hζ hw hζp hwp σ t =
      σ⁻¹ • planarSobolev m ζ hζ hζp +
        planarSobolev m (w (t / σ ^ 2)) (hw (t / σ ^ 2)) (hwp (t / σ ^ 2)) :=
  planarSobolev_scaledField m ζ (w (t / σ ^ 2)) hζ (hw (t / σ ^ 2))
    hζp (hwp (t / σ ^ 2)) σ⁻¹

theorem shiftedSobolev_zero (m : ℕ) (ζ : Plane → Plane) (w : ℝ → Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hζp : ∀ p n, ζ (p + shift 1 n) = ζ p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p) (σ : ℝ) :
    shiftedSobolev m ζ w hζ hw hζp hwp σ 0 =
      σ⁻¹ • planarSobolev m ζ hζ hζp + planarSobolev m (w 0) (hw 0) (hwp 0) := by
  simp only [shiftedSobolev_eq, zero_div]

theorem shiftedSobolev_endpoint (m : ℕ) (ζ : Plane → Plane) (w : ℝ → Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hζp : ∀ p n, ζ (p + shift 1 n) = ζ p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p) (σ : ℝ) (hσ : σ ≠ 0) :
    shiftedSobolev m ζ w hζ hw hζp hwp σ (σ ^ 2) =
      σ⁻¹ • planarSobolev m ζ hζ hζp + planarSobolev m (w 1) (hw 1) (hwp 1) := by
  simp only [shiftedSobolev_eq, div_self (pow_ne_zero 2 hσ)]

/-- The implemented quadratic word is exactly the remainder endpoint if
the free endpoint map agrees with this particular genuine physical curve. -/
theorem quadraticWord_eq_remainder (m : ℕ)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (ζ : Plane → Plane) (w : ℝ → Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hζp : ∀ p n, ζ (p + shift 1 n) = ζ p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p) (σ : ℝ) (hσ : 0 < σ)
    (hendpoint : Φ (σ ^ 2) (shiftedSobolev m ζ w hζ hw hζp hwp σ 0) =
      shiftedSobolev m ζ w hζ hw hζp hwp σ (σ ^ 2)) :
    QuadraticAvailability.quadraticWord Φ (σ ^ 2) (planarSobolev m ζ hζ hζp)
      (planarSobolev m (w 0) (hw 0) (hwp 0)) =
      planarSobolev m (w 1) (hw 1) (hwp 1) := by
  rw [QuadraticAvailability.quadraticWord_apply, Real.sqrt_sq hσ.le]
  rw [add_comm, ← shiftedSobolev_zero m ζ w hζ hw hζp hwp σ, hendpoint,
    shiftedSobolev_endpoint m ζ w hζ hw hζp hwp σ (ne_of_gt hσ)]
  abel

/-- The derivative of the actual shifted Sobolev curve at physical time sigma^2*r. -/
theorem shiftedSobolev_hasDerivAt (m : ℕ) (ζ : Plane → Plane) (w : ℝ → Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hζp : ∀ p n, ζ (p + shift 1 n) = ζ p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p)
    (wdot : Sobolev (m : ℝ)) (σ r : ℝ) (hσ : σ ≠ 0)
    (hwd : HasDerivAt (fun t => planarSobolev m (w t) (hw t) (hwp t)) wdot r) :
    HasDerivAt (shiftedSobolev m ζ w hζ hw hζp hwp σ)
      ((σ ^ 2)⁻¹ • wdot) (σ ^ 2 * r) := by
  have hr : r = (σ ^ 2 * r) / σ ^ 2 := by field_simp
  have ht : HasDerivAt (fun t : ℝ => t / σ ^ 2) (σ ^ 2)⁻¹ (σ ^ 2 * r) := by
    simpa only [id_eq, one_div] using (hasDerivAt_id (σ ^ 2 * r)).div_const (σ ^ 2)
  have hcomp := (hwd.scomp_of_eq (σ ^ 2 * r) ht hr).const_add
    (σ⁻¹ • planarSobolev m ζ hζ hζp)
  have heq : shiftedSobolev m ζ w hζ hw hζp hwp σ =
      fun t => σ⁻¹ • planarSobolev m ζ hζ hζp +
        planarSobolev m (w (t / σ ^ 2)) (hw (t / σ ^ 2)) (hwp (t / σ ^ 2)) := by
    funext t
    exact shiftedSobolev_eq m ζ w hζ hw hζp hwp σ t
  rw [heq]
  simpa only [Function.comp_def] using hcomp

/-- The residual identity with the genuine time derivative of the physical field. -/
theorem physical_time_shifted_residual (m : ℕ) (ζ : Plane → Plane)
    (w : ℝ → Plane → Plane) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hζp : ∀ p n, ζ (p + shift 1 n) = ζ p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p)
    (wdot : Sobolev (m : ℝ)) (σ ν r : ℝ) (hσ : σ ≠ 0)
    (hwd : HasDerivAt (fun t => planarSobolev m (w t) (hw t) (hwp t)) wdot r) :
    σ ^ 2 • navierStokesResidual m (shiftedField ζ w σ (σ ^ 2 * r))
      (shiftedField_contDiff hζ hw σ (σ ^ 2 * r))
      (shiftedField_periodic hζp hwp σ (σ ^ 2 * r))
      (deriv (shiftedSobolev m ζ w hζ hw hζp hwp σ) (σ ^ 2 * r)) 0 ν =
      wdot + selfConvection m ζ hζ hζp +
        shiftedResidual m ζ (w r) hζ (hw r) hζp (hwp r) σ ν := by
  rw [(shiftedSobolev_hasDerivAt m ζ w hζ hw hζp hwp wdot σ r hσ hwd).deriv]
  have hr : (σ ^ 2 * r) / σ ^ 2 = r := by field_simp
  simp only [shiftedField, hr]
  exact physical_shifted_residual m ζ (w r) hζ (hw r) hζp (hwp r) wdot σ ν hσ

/-- A free physical solution therefore gives the exact remainder equation. -/
theorem remainder_equation_of_free (m : ℕ) (ζ : Plane → Plane)
    (w : ℝ → Plane → Plane) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hζp : ∀ p n, ζ (p + shift 1 n) = ζ p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p)
    (wdot : Sobolev (m : ℝ)) (σ ν r : ℝ) (hσ : σ ≠ 0)
    (hwd : HasDerivAt (fun t => planarSobolev m (w t) (hw t) (hwp t)) wdot r)
    (hfree : navierStokesResidual m (shiftedField ζ w σ (σ ^ 2 * r))
      (shiftedField_contDiff hζ hw σ (σ ^ 2 * r))
      (shiftedField_periodic hζp hwp σ (σ ^ 2 * r))
      (deriv (shiftedSobolev m ζ w hζ hw hζp hwp σ) (σ ^ 2 * r)) 0 ν = 0) :
    wdot + selfConvection m ζ hζ hζp =
      -shiftedResidual m ζ (w r) hζ (hw r) hζp (hwp r) σ ν := by
  have heq := physical_time_shifted_residual m ζ w hζ hw hζp hwp wdot σ ν r hσ hwd
  rw [hfree, smul_zero] at heq
  exact eq_neg_of_add_eq_zero_left heq.symm

section Endpoint

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Exact affine-comparison derivative, with no energy estimate needed. -/
theorem error_hasDerivAt {w : ℝ → X} {wdot b : X} {r : ℝ}
    (hwd : HasDerivAt w wdot r) :
    HasDerivAt (fun t => w t - (w 0 - t • b)) (wdot + b) r := by
  have hc : HasDerivAt (fun t : ℝ => w 0 - t • b) (-b) r := by
    simpa only [id_eq, one_smul, zero_sub, Pi.sub_def] using
      (hasDerivAt_const r (w 0)).sub ((hasDerivAt_id r).smul_const b)
  simpa only [sub_neg_eq_add, Pi.sub_def] using hwd.sub hc

/-- A bounded residual controls the whole shifted-pulse error on [0,1]. -/
theorem norm_error_le_of_residual {w : ℝ → X} {wdot residual : ℝ → X}
    {b : X} {C : ℝ}
    (hwd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt w (wdot r) r)
    (heq : ∀ r ∈ Icc (0 : ℝ) 1, wdot r + b = -residual r)
    (hbound : ∀ r ∈ Ico (0 : ℝ) 1, ‖residual r‖ ≤ C) :
    ∀ r ∈ Icc (0 : ℝ) 1, ‖w r - (w 0 - r • b)‖ ≤ C * r := by
  have hd : ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => w t - (w 0 - t • b)) (-residual r)
        (Icc (0 : ℝ) 1) r := by
    intro r hr
    rw [← heq r hr]
    exact (error_hasDerivAt (hwd r hr)).hasDerivWithinAt
  have hb : ∀ r ∈ Ico (0 : ℝ) 1, ‖-residual r‖ ≤ C := by
    intro r hr
    simpa only [norm_neg] using hbound r hr
  intro r hr
  simpa only [zero_smul, sub_zero, sub_self] using
    norm_image_sub_le_of_norm_deriv_le_segment' hd hb r hr

theorem norm_endpoint_error_le_of_residual {w : ℝ → X} {wdot residual : ℝ → X}
    {b : X} {C : ℝ}
    (hwd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt w (wdot r) r)
    (heq : ∀ r ∈ Icc (0 : ℝ) 1, wdot r + b = -residual r)
    (hbound : ∀ r ∈ Ico (0 : ℝ) 1, ‖residual r‖ ≤ C) :
    ‖w 1 - (w 0 - b)‖ ≤ C := by
  simpa only [one_smul, mul_one] using
    norm_error_le_of_residual hwd heq hbound 1 (by constructor <;> norm_num)

/-- Uniform convergence follows from the actual derivative equation and a
uniformly small residual, rather than being supplied as a limit premise. -/
theorem tendstoUniformlyOn_of_residual {ι : Type*} {l : Filter ι}
    {w wdot residual : ι → ℝ → X} {x b : X} {σ : ι → ℝ} {K : ℝ}
    (hσlim : Tendsto σ l (𝓝 0)) (hK : 0 ≤ K)
    (hσ : ∀ᶠ i in l, 0 ≤ σ i)
    (hstart : ∀ᶠ i in l, w i 0 = x)
    (hwd : ∀ᶠ i in l, ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (w i) (wdot i r) r)
    (heq : ∀ᶠ i in l, ∀ r ∈ Icc (0 : ℝ) 1, wdot i r + b = -residual i r)
    (hbound : ∀ᶠ i in l, ∀ r ∈ Ico (0 : ℝ) 1, ‖residual i r‖ ≤ σ i * K) :
    TendstoUniformlyOn w (fun r => x - r • b) l (Icc (0 : ℝ) 1) := by
  apply ScaledEstimates.tendstoUniformlyOn_of_norm_error_bound hσlim
  filter_upwards [hσ, hstart, hwd, heq, hbound] with i hiσ hi0 hid hie hib
  intro r hr
  have h := norm_error_le_of_residual hid hie hib r hr
  rw [hi0] at h
  exact h.trans (mul_le_of_le_one_right (mul_nonneg hiσ hK) hr.2)

theorem tendsto_endpoint_of_residual {ι : Type*} {l : Filter ι}
    {w wdot residual : ι → ℝ → X} {x b : X} {σ : ι → ℝ} {K : ℝ}
    (hσlim : Tendsto σ l (𝓝 0)) (hK : 0 ≤ K)
    (hσ : ∀ᶠ i in l, 0 ≤ σ i)
    (hstart : ∀ᶠ i in l, w i 0 = x)
    (hwd : ∀ᶠ i in l, ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (w i) (wdot i r) r)
    (heq : ∀ᶠ i in l, ∀ r ∈ Icc (0 : ℝ) 1, wdot i r + b = -residual i r)
    (hbound : ∀ᶠ i in l, ∀ r ∈ Ico (0 : ℝ) 1, ‖residual i r‖ ≤ σ i * K) :
    Tendsto (fun i => w i 1) l (𝓝 (x - b)) := by
  simpa only [one_smul] using
    (tendstoUniformlyOn_of_residual hσlim hK hσ hstart hwd heq hbound).tendsto_at
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)

end Endpoint

/-- Actual free evolution plus an actual residual bound implies the endpoint
estimate. The residual here is the explicit physical expression defined above. -/
theorem physical_endpoint_error_le (m : ℕ) (ζ : Plane → Plane)
    (w : ℝ → Plane → Plane) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hζp : ∀ p n, ζ (p + shift 1 n) = ζ p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p)
    (wdot : ℝ → Sobolev (m : ℝ)) (σ ν C : ℝ) (hσ : σ ≠ 0)
    (hwd : ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => planarSobolev m (w t) (hw t) (hwp t)) (wdot r) r)
    (hfree : ∀ r ∈ Icc (0 : ℝ) 1,
      navierStokesResidual m (shiftedField ζ w σ (σ ^ 2 * r))
        (shiftedField_contDiff hζ hw σ (σ ^ 2 * r))
        (shiftedField_periodic hζp hwp σ (σ ^ 2 * r))
        (deriv (shiftedSobolev m ζ w hζ hw hζp hwp σ) (σ ^ 2 * r)) 0 ν = 0)
    (hbound : ∀ r ∈ Ico (0 : ℝ) 1,
      ‖shiftedResidual m ζ (w r) hζ (hw r) hζp (hwp r) σ ν‖ ≤ C) :
    ‖planarSobolev m (w 1) (hw 1) (hwp 1) -
      (planarSobolev m (w 0) (hw 0) (hwp 0) - selfConvection m ζ hζ hζp)‖ ≤ C := by
  apply norm_endpoint_error_le_of_residual hwd
    (fun r hr => remainder_equation_of_free m ζ w hζ hw hζp hwp
      (wdot r) σ ν r hσ (hwd r hr) (hfree r hr)) hbound

end FlowAnalysis.ShiftedPhysicalScaling
