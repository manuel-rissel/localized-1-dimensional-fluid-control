module
public import SingleControl.Theorems.Reflection
public import Planar.InletProof.Normalize

/-! # Signed transported volumes through the original arclength intervals -/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open scoped Topology ContDiff InnerProductSpace
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω}

variable {c : Arcs Ω Γ} (p : Densities c)

/-- Integral of the prescribed normal velocity over an arclength interval.
This is the same normal signal used in the weak boundary identity. -/
def arcFlux (I : Set ℝ) (α : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y in I, α t * (p.v y - p.u y)

theorem inlet_flux (α : ℝ → ℝ) :
    arcFlux p (Ioo 0 c.L) α = -α := by
  ext t
  have hu : (∫ y in Ioo 0 c.L, p.u y) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero p.in_off,p.mass_u]
  rw [arcFlux,integral_const_mul]
  have he : (∫ y in Ioo 0 c.L, p.v y - p.u y) = ∫ y in Ioo 0 c.L, -p.u y :=
    setIntegral_congr_fun measurableSet_Ioo fun _ hy => Planar.InletProof.flux_in p hy
  rw [he,integral_neg,hu,mul_neg_one,Pi.neg_apply]

theorem outlet_flux (α : ℝ → ℝ) :
    arcFlux p (Ioo c.d c.e) α = α := by
  ext t
  rw [arcFlux,integral_const_mul]
  have he : (∫ y in Ioo c.d c.e, p.v y - p.u y) = ∫ y in Ioo c.d c.e, p.v y :=
    setIntegral_congr_fun measurableSet_Ioo fun _ hy => Planar.InletProof.flux_out p hy
  rw [he,setIntegral_eq_integral_of_forall_compl_eq_zero p.out_off,p.mass_v,mul_one]

theorem volumes {b ζ : ℝ} {α : ℝ → ℝ} (ha : Wall.Admissible T b ζ α) :
    (∀ t, arcFlux p (Ioo 0 c.L) α t + arcFlux p (Ioo c.d c.e) α t = 0) ∧
    ∀ I ∈ ({Ioo 0 c.L,Ioo c.d c.e} : Set (Set ℝ)),
      (∫ t in (0:ℝ)..T, arcFlux p I α t) = 0 ∧
      ∀ t ∈ Icc 0 T, |∫ s in (0:ℝ)..t, arcFlux p I α s| < ζ := by
  refine ⟨by simp [inlet_flux,outlet_flux],?_⟩
  intro I hI
  rcases mem_insert_iff.mp hI with rfl|hi
  · simpa only [inlet_flux,Pi.neg_apply,intervalIntegral.integral_neg,abs_neg,neg_eq_zero]
      using And.intro ha.zero ha.small
  · rw [mem_singleton_iff.mp hi,outlet_flux]
    exact ⟨ha.zero,ha.small⟩

end SingleControl.Theorems
