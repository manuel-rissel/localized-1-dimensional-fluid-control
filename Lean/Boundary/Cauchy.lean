module

public import Boundary.Potential
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Non-stagnation from the half-plane Neumann formula

This is an alternative to the winding-number argument. It is conditional
on the half-plane parametrizations and their Neumann integral identities.
The parametrization is allowed to reverse orientation.

For an interior point put its preimage at i and call the real boundary
coordinate s. Choose the pole on the complementary arc and a separator k
between the two gates. The projection of the gradient in direction (1,k)
has integrand (s-k)g/(1+s²), where g is the signed flux density. This
is positive on both gates. At a wall point outside the open gates put its
preimage at 0 and the pole on the other complementary arc. The tangential
derivative has integrand g/s, again positive on both gates. The bump is
flat at the endpoints. Integrability there is included in the input.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set MeasureTheory Spatial

namespace HalfPlane

def flux (y : ℝ) : ℝ := (GatePair.P₁ y).1 - (GatePair.P₂ y).1 / 4

def Ordered (s : ℝ → ℝ) (k : ℝ) : Prop :=
  (∀ y ∈ Ioo (1:ℝ) 2, s y < k) ∧ (∀ y ∈ Ioo (3:ℝ) 4, k < s y)

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}

/-- Only the chart properties used to express the Neumann formula are
recorded. Its boundary labels need only be given on the two gates. -/
structure Parametrization (c : Chart Ω Γ) (p x : Plane) (F : Plane → Plane)
    (s : ℝ → ℝ) : Prop where
  domain : BijOn F {z : Plane | 0 < z.2} Ω
  center : F p = x
  regular : DifferentiableAt ℝ F p
  wall : ∀ y ∈ Ioo (1:ℝ) 2 ∪ Ioo (3:ℝ) 4, F (s y,0) = c.ξ y

def density (s : ℝ → ℝ) (y : ℝ) := flux y / (1 + s y ^ 2)

/-- The two Cartesian derivatives at i and the tangential derivative
at 0 of the Neumann logarithmic potential. The measure on the chart is
g(y)dy, since the speed cancels the physical flux normalization. -/
structure Formula (c : Chart Ω Γ) (H : Plane → ℝ) : Prop where
  interior : ∀ x ∈ Ω, ∃ (F : Plane → Plane) (s : ℝ → ℝ) (k : ℝ),
    Parametrization c (0,1) x F s ∧ Ordered s k ∧
    Integrable (density s) ∧ Integrable (fun y => s y * density s y) ∧
    Real.pi * fderiv ℝ (H ∘ F) (0,1) (1,0) = ∫ y, s y * density s y ∧
    Real.pi * fderiv ℝ (H ∘ F) (0,1) (0,1) = -(∫ y, density s y)
  wall : ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo 1 2 → x ∉ c.ξ '' Ioo 3 4 →
    ∃ (F : Plane → Plane) (s : ℝ → ℝ), Parametrization c (0,0) x F s ∧ Ordered s 0 ∧
    Integrable (fun y => flux y / s y) ∧
    Real.pi * fderiv ℝ (H ∘ F) (0,0) (1,0) = ∫ y, flux y / s y

theorem flux_zero {y : ℝ} (hi : y ∉ Ioo (1:ℝ) 2) (ho : y ∉ Ioo (3:ℝ) 4) :
    flux y = 0 := by
  simp [flux,GatePair.P₁,GatePair.P₂_off y hi ho,GatePair.f_off y hi,GatePair.g_off y ho]

theorem integral_positive {u : ℝ → ℝ} (hu : Integrable u)
    (hi : ∀ y ∈ Ioo (1:ℝ) 2, 0 < u y) (ho : ∀ y ∈ Ioo (3:ℝ) 4, 0 < u y)
    (hz : ∀ y, flux y = 0 → u y = 0) : 0 < ∫ y, u y := by
  have h : 0 ≤ u := by
    intro y
    by_cases h₁ : y ∈ Ioo (1:ℝ) 2
    · exact (hi y h₁).le
    by_cases h₂ : y ∈ Ioo (3:ℝ) 4
    · exact (ho y h₂).le
    exact (hz y (flux_zero h₁ h₂)).symm.le
  rw [integral_pos_iff_support_of_nonneg h hu]
  have hs : Ioo (1:ℝ) 2 ⊆ Function.support u := fun _ hy => (hi _ hy).ne'
  exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (by norm_num : (1:ℝ) < 2))).trans_le
    (measure_mono hs)

theorem separated {s : ℝ → ℝ} {k : ℝ} (ho : Ordered s k)
    (h₁ : Integrable (density s)) (h₂ : Integrable (fun y => s y * density s y)) :
    k * (∫ y, density s y) < ∫ y, s y * density s y := by
  rw [← sub_pos, ← integral_const_mul, ← integral_sub h₂ (h₁.const_mul k)]
  apply integral_positive (h₂.sub (h₁.const_mul k))
  · intro y hy
    rw [Pi.sub_apply,← sub_mul]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (ho.1 y hy))
      (div_neg_of_neg_of_pos (GatePair.inlet_flux y hy).2.2 (by positivity))
  · intro y hy
    rw [Pi.sub_apply,← sub_mul]
    exact mul_pos (sub_pos.mpr (ho.2 y hy))
      (div_pos (GatePair.outlet_flux y hy).2.2 (by positivity))
  · intro y hy
    simp [density,hy]

theorem tangential {s : ℝ → ℝ} (ho : Ordered s 0)
    (h : Integrable (fun y => flux y / s y)) : 0 < ∫ y, flux y / s y := by
  apply integral_positive h
  · exact fun y hy => div_pos_of_neg_of_neg (GatePair.inlet_flux y hy).2.2 (ho.1 y hy)
  · exact fun y hy => div_pos (GatePair.outlet_flux y hy).2.2 (ho.2 y hy)
  · intro y hy
    simp [hy]

theorem Formula.nonzero {H ψ : Plane → ℝ} (h : Formula c H)
    (hgrad : ∀ x ∈ closure Ω, HasFDerivAt H (Transit.dot (Extension.field ψ x)) x)
    (hflux : ∀ y ∈ Ioo (0:ℝ) 5, Transit.dot (c.n y 0,c.n y 1)
      (Extension.field ψ (c.ξ y)) = (c.trace 1 (-(1/4)) y).1)
    (x : Plane) (hx : x ∈ closure Ω) : Extension.field ψ x ≠ 0 := by
  intro hz
  have zero {p : Plane} {F : Plane → Plane} {s : ℝ → ℝ}
      (hp : Parametrization c p x F s) (v : Plane) :
      fderiv ℝ (H ∘ F) p v = 0 := by
    rw [fderiv_comp _ (by rw [hp.center]; exact (hgrad x hx).differentiableAt) hp.regular,
      hp.center,(hgrad x hx).fderiv,hz]
    simp [Transit.dot]
  by_cases hi : x ∈ Ω
  · obtain ⟨F,s,k,hp,ho,h₁,h₂,ha,hb⟩ := h.interior x hi
    have he := separated ho h₁ h₂
    rw [← ha, neg_eq_iff_eq_neg.mp hb.symm] at he
    simp [zero hp] at he
  have hf : x ∈ frontier Ω := ⟨hx, fun h => hi (interior_subset h)⟩
  have impossible (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 5) (he : c.ξ y = x) : flux y = 0 := by
    have e := hflux y hy
    rw [he,hz,map_zero] at e
    have h' := congrArg Prod.fst (c.trace_times_speed 1 (-(1/4)) y)
    simp only [Prod.smul_fst,Prod.fst_add,smul_eq_mul,← e,mul_zero] at h'
    unfold flux
    linarith
  have hI : x ∉ c.ξ '' Ioo 1 2 := by
    rintro ⟨y,hy,he⟩
    exact (GatePair.inlet_flux y hy).2.2.ne (impossible y (PotentialData.inlet_sub hy) he)
  have hO : x ∉ c.ξ '' Ioo 3 4 := by
    rintro ⟨y,hy,he⟩
    exact (GatePair.outlet_flux y hy).2.2.ne' (impossible y (PotentialData.outlet_sub hy) he)
  obtain ⟨F,s,hp,ho,ht,ha⟩ := h.wall x hf hI hO
  have he := tangential ho ht
  rw [← ha, zero hp,mul_zero] at he
  exact he.false

/-- Enter the steady-flow construction without a non-stagnation hypothesis. -/
def Formula.potentialData {H ψ : Plane → ℝ} (h : Formula c H)
    (dom : Domain Ω Γ) (smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (grad : ∀ x ∈ closure Ω, HasFDerivAt H (Transit.dot (Extension.field ψ x)) x)
    (flux : ∀ y ∈ Ioo (0:ℝ) 5, Transit.dot (c.n y 0,c.n y 1)
      (Extension.field ψ (c.ξ y)) = (c.trace 1 (-(1/4)) y).1)
    (outer : ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo 1 4 → ψ x = ψ (c.ξ 1)) :
    PotentialData c :=
  ⟨dom,ψ,H,smooth,grad,h.nonzero grad flux,flux,outer⟩

end HalfPlane
end LocalizedBoundary
