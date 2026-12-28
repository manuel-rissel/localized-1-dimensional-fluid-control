module

public import Planar.Interior

/-!
# Angular coordinates for the rigid wall moments

The parameter is the closed interval of arguments on the unit circle.
The duplicate endpoint is null. The weight includes the speed of the
curve, so integration uses Lebesgue measure in the angle variable.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff

abbrev WallParameter := ↥(Icc (-Real.pi) Real.pi)

def angularMeasure : Measure WallParameter := Measure.comap Subtype.val volume

instance : Nonempty WallParameter :=
  ⟨⟨0,neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩⟩

theorem angularMeasure_apply (s : Set WallParameter) :
    angularMeasure s = volume (Subtype.val '' s) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply volume s

instance : IsFiniteMeasure angularMeasure where
  measure_univ_lt_top := by
    rw [angularMeasure_apply]
    have hs : Subtype.val '' (univ : Set WallParameter) ⊆ Icc (-Real.pi) Real.pi :=
      image_subset_iff.mpr fun t _ => t.property
    exact lt_of_le_of_lt (measure_mono hs) measure_Icc_lt_top

instance : NullSingletonClass angularMeasure where
  measure_singleton x := by rw [angularMeasure_apply, image_singleton, measure_singleton]

instance : angularMeasure.IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨x,hx⟩ := hne
    have hc : (x : ℝ) ∈ closure (Ioo (-Real.pi) Real.pi) := by
      rw [closure_Ioo (by linarith [Real.pi_pos] : -Real.pi ≠ Real.pi)]
      exact x.property
    have hn := mem_closure_iff.mp hc V hV hx
    rw [angularMeasure_apply]
    refine ne_of_gt (lt_of_lt_of_le ((hV.inter isOpen_Ioo).measure_pos volume hn)
      (measure_mono ?_))
    intro y hy
    exact ⟨⟨y,Ioo_subset_Icc_self hy.2⟩,hy.1,rfl⟩

/-- A regular closed parametrization and independent coordinates for
the normal components of rigid motions multiplied by arclength.
A local defining function can change the scale of the normal. -/
structure WallGeometry (Ω : Set Plane) where
  γ : ℝ → Plane
  regular : ContDiff ℝ 1 γ
  immersion : ∀ t : ℝ, deriv γ t ≠ 0
  endpoints : γ Real.pi = γ (-Real.pi)
  onWall : ∀ t : ℝ, γ t ∈ frontier Ω
  covers : ∀ x ∈ frontier Ω, ∃ t : WallParameter, γ t.val = x
  n : ℕ
  b : C(WallParameter, Fin n → ℝ)
  coeff : Four → (Fin n → ℝ) →ₗ[ℝ] ℝ
  mean : (∫ t, b t ∂angularMeasure) = 0
  spans : Submodule.span ℝ (range b) = ⊤
  velocity : ∀ p : Four, ∀ t : WallParameter, coeff p (b t) = -deriv (p.eval ∘ γ) t.val
  normals : ∀ x ∈ frontier Ω, ∃ (ρ : Plane → ℝ) (b : Fin n → ℝ),
    ContDiff ℝ ∞ ρ ∧ gradient ρ x ≠ 0 ∧ (∀ᶠ y in 𝓝 x, y ∈ Ω ↔ ρ y < 0) ∧
    ∀ p : Four, fderiv ℝ ρ x (Extension.field p.eval x) = coeff p b

end Planar.Interior
