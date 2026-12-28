module
public import SingleControl.Theorems.TorqueRadial
public import SingleControl.UniformReturnCharge

/-! # The two integrals of the corrected disk vorticity -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Torque
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage Shifts WallEvolution AngularExample DiskControl
open SingleControl.Energy
open SingleControl.UniformReturn.Bounded
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {o : Plane} {R : ℝ}
local notation "μ" => volume.restrict Ω

variable {f : Plane → ℝ} {U : Data Ω}

/-- The physical moment agrees with the quadratic weight even when the
circulation of the test velocity does not vanish. -/
theorem physical_moment (dom : Domain Ω Γ) (hd : Ω = disk o R) (hr : 0 < R)
    (hf : ContDiff ℝ ∞ f) (hi : tsupport f ⊆ Ω) (hu : ⇑U.1 =ᵐ[μ] f) :
    angular dom (view dom U) = coefficient Ω o R f := by
  have h : ⇑(curl Ω (state dom U)) =ᵐ[μ] f := by
    rw [state,curl_reconstruction]
    exact hu
  have h₀ : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport (compact_of_inside dom hi)
  have h₁ : Integrable (fun x => Profile.sq (x-o) * f x) volume := (((Seed.sq_smooth.continuous.comp
    (continuous_id.sub continuous_const : Continuous (fun x : Plane => x-o)))).mul hf.continuous
    ).integrable_of_hasCompactSupport ((compact_of_inside dom hi).mul_left)
  change axial dom (val Ω (state dom U)) = _
  rw [axial_weight dom hd hr,moment,circulation,integral_congr_ae h,
    integral_congr_ae (h.mono fun x hx => congrArg (Profile.sq (x-o) * ·) hx)]
  simp only [coefficient,weight,sub_mul]
  rw [integral_sub h₁.integrableOn ((h₀.const_mul _).integrableOn),integral_const_mul]

theorem coefficient_lap (dom : Domain Ω Γ) (hf : ContDiff ℝ ∞ f) (hi : tsupport f ⊆ Ω)
    (o : Plane) (R : ℝ) :
    coefficient Ω o R (planarLap f) = 4 * ∫ x, f x := by
  let p : Four := ⟨Profile.sq o - R^2,-2*o.1,-2*o.2,1⟩
  have hp (x : Plane) : p.eval x = weight o R x := by
    simp only [p,Four.eval,weight,Profile.sq,Prod.fst_sub,Prod.snd_sub]
    ring
  simpa only [coefficient,hp,show p.radial = 1 from rfl,mul_one] using
    four_lap_on_domain p hf (compact_of_inside dom hi) hi

theorem weight_integrable (dom : Domain Ω Γ) (o : Plane) (R : ℝ)
    (hf : ContDiff ℝ ∞ f) (hi : tsupport f ⊆ Ω) :
    Integrable (fun x => weight o R x * f x) μ := by
  have hw : Continuous (weight o R) := (Seed.sq_smooth.continuous.comp
    (continuous_id.sub continuous_const)).sub continuous_const
  exact ((hw.mul hf.continuous).integrable_of_hasCompactSupport
    (compact_of_inside dom hi).mul_left).integrableOn

theorem corrected_moments (dom : Domain Ω Γ) (o : Plane) (R : ℝ)
    (hf : ContDiff ℝ ∞ f) (hi : tsupport f ⊆ Ω) (hm : (∫ x, f x) = 1) :
    let ζ := corrected (coefficient Ω o R f) f
    (∫ x, ζ x) = 1/4 ∧ coefficient Ω o R ζ = 0 := by
  have hl := planarLap_smooth hf
  have hj := (planarLap_support f).trans hi
  have hx : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport (compact_of_inside dom hi)
  have hy : Integrable (planarLap f) volume := hl.continuous.integrable_of_hasCompactSupport (compact_of_inside dom hj)
  have he := coefficient_lap dom hf hi o R
  let b := coefficient Ω o R f
  constructor
  · simp only [corrected,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [integral_sub (hx.const_mul _) (hy.const_mul _),integral_const_mul,integral_const_mul,
      lap_mass hf (compact_of_inside dom hi),hm]
    ring
  · change (∫ x in Ω, weight o R x * ((1/4) * f x - b/16 * planarLap f x)) = 0
    simp_rw [mul_sub,mul_left_comm (weight o R _) (1/4),mul_left_comm (weight o R _) (b/16)]
    rw [integral_sub ((weight_integrable dom o R hf hi).const_mul _)
      ((weight_integrable dom o R hl hj).const_mul _),integral_const_mul,integral_const_mul]
    change 1/4 * b - b/16 * coefficient Ω o R (planarLap f) = 0
    rw [he,hm]
    ring

end SingleControl.Theorems.Torque
