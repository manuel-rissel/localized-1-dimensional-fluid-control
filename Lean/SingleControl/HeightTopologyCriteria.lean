module
public import SingleControl.HeightTopologyOutlets
public import SingleControl.HeightTopologyBump
public import SingleControl.HeightTopologyDensity
public import SingleControl.InletCombination

/-! # Control consequences and one-parameter inlet families -/

@[expose] public noncomputable section
namespace SingleControl.HeightTopology
open Set Filter TopologicalSpace Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}


open SingleControl.Reflection SingleControl.Wall LocalizedBoundary MeasureTheory
variable {φ B : ℝ → ℝ}

theorem test_controls (dom : Domain Ω Γ) (hφ : Trace c φ) (h : InletTest p φ) :
    LocalSaturation dom p φ ∧ Steering p φ := by
  have hn := noReflection_of_test hφ h
  have hc := reflection_criterion dom hφ h.1
  exact ⟨hc.1.mp hn,hc.2.1.mp hn⟩

theorem moment_controls (dom : Domain Ω Γ) (hφ : Trace c φ) (h : moment p φ ≠ 0) :
    LocalSaturation dom p φ ∧ Steering p φ :=
  test_controls dom hφ (test_of_moment hφ h)

theorem Asymmetric.controls (dom : Domain Ω Γ) (ha : Asymmetric p) (hp : NoPlateau p)
    (hφ : Trace c φ) (hn : φ ≠ 0) : LocalSaturation dom p φ ∧ Steering p φ :=
  test_controls dom hφ (ha.test hp hφ hn)

theorem example_controls (dom : Domain Ω Γ) (p : Densities c) (hφ : Trace c φ)
    (hn : φ ≠ 0) : LocalSaturation dom (exampleDensity p) φ ∧ Steering (exampleDensity p) φ :=
  (example_asymmetric p).controls dom (analytic_varies (example_analytic p)) hφ hn

theorem bump_odd (dom : Domain Ω Γ) (hp : p.u = standardBump 0 c.L) (hφ : Trace c φ)
    (hn : φ ≠ 0) (ho : ∀ x, φ (c.L-x) = -φ x) (hg : OutletAsymmetric p) :
    moment p φ = 0 ∧ ¬ HeightTest p φ ∧ LocalSaturation dom p φ ∧ Steering p φ := by
  have he : ∀ x, p.u (c.L-x) = p.u x := by rw [hp]; exact bump_even c
  exact ⟨moment_of_parity p he ho,odd_excludes he ho,
    hg.controls dom hφ ((bump_varies hp).overlap hφ hn)⟩

theorem ratio_controls (dom : Domain Ω Γ) (hφ : Trace c φ) (hn : φ ≠ 0)
    (hm : StrictMonoOn (p.u / r.u) (Ioo 0 c.L) ∨ StrictAntiOn (p.u / r.u) (Ioo 0 c.L)) :
    (LocalSaturation dom p φ ∧ Steering p φ) ∨ (LocalSaturation dom r φ ∧ Steering r φ) :=
  (monotone_ratio hφ hn hm).imp (test_controls dom hφ) (test_controls dom hφ)

/-- Every affine perturbation that is positive after normalization is allowed.
The normalizing denominator need only be nonzero. -/
theorem affine_family {A : Set ℝ} {P : A → Densities c} {m : A → ℝ}
    (hm : StrictMonoOn (B / p.u) (Ioo 0 c.L) ∨ StrictAntiOn (B / p.u) (Ioo 0 c.L))
    (hn : ∀ i, m i ≠ 0)
    (hP : ∀ i x, x ∈ Ioo 0 c.L → (P i).u x = (p.u x + i.val*B x)/m i) :
    RatioFamily P := by
  refine ratio_of_affine (A := fun i => 1/m i) (B := fun i => i.val/m i)
    p.in_pos hm (fun i x hx => ?_) (fun i j hij => ?_)
  · rw [hP _ _ hx,Pi.div_apply]
    have hf := (p.in_pos x hx).ne'
    have hz := hn i
    field_simp
  rw [div_mul_div_comm,div_mul_div_comm,← sub_div,one_mul,mul_one]
  exact div_ne_zero (sub_ne_zero.mpr (fun he => hij (Subtype.ext he))) (mul_ne_zero (hn i) (hn j))

def centred (p : Densities c) (y : ℝ) :=
  (y/c.L - ∫ z, (z/c.L) * p.u z) * p.u y

theorem centred_direction (p : Densities c) :
    Trace c (centred p) ∧ (∫ y, centred p y) = 0 ∧
    StrictMonoOn (centred p / p.u) (Ioo 0 c.L) := by
  have hc : HasCompactSupport p.u :=
    HasCompactSupport.of_support_subset_isCompact (K := Icc 0 c.L) isCompact_Icc
      fun y hy => Ioo_subset_Icc_self (by_contra fun h => hy (p.in_off y h))
  have hi : Integrable p.u := p.smooth_u.continuous.integrable_of_hasCompactSupport hc
  have hj : Integrable (fun x => x/c.L * p.u x) :=
    ((continuous_id.div_const _).mul p.smooth_u.continuous).integrable_of_hasCompactSupport hc.mul_left
  refine ⟨⟨((contDiff_id.div_const _).sub contDiff_const).mul p.smooth_u,
    fun x hx => by rw [centred,p.in_off _ hx,mul_zero]⟩,?_,?_⟩
  · simp only [centred,sub_mul]
    rw [integral_sub hj (hi.const_mul _),integral_const_mul,p.mass_u,mul_one,sub_self]
  intro x hx y hy hxy
  simp only [Pi.div_apply,centred,mul_div_cancel_right₀ _ (p.in_pos _ hx).ne',
    mul_div_cancel_right₀ _ (p.in_pos _ hy).ne']
  exact sub_lt_sub_right (div_lt_div_of_pos_right hxy c.pos) _

end SingleControl.HeightTopology
