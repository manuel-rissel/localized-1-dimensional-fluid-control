module
public import Boundary.AngleHarmonic
public import Boundary.PotentialExtension

/-!
# Comparison of angular and Dirichlet data on the real line

On the arc the datum is the negative primitive of the normal flux. On
either complementary ray the sign of the angle is constant in the limit,
so the vanishing total flux gives zero there.
-/
@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Filter Spatial HalfPlane MeasureTheory Real
open scoped Topology

namespace HalfPlane

theorem band_of_flux : Function.support flux ⊆ Icc (1:ℝ) 4 := by
  intro y hy
  exact band (by by_contra h; exact hy (off_gates h))

theorem angle_off {s : ℝ → ℝ} (hs : Continuous s) (ho : StrictMonoOn s (Icc 0 5))
    {r : ℝ} (hr : r ∉ s '' Ioo (0:ℝ) 5) :
    Tendsto (angleStream s) (𝓝[upper] (r,0)) (𝓝 0) := by
  have hh : r ∉ Icc (s 1) (s 4) := by
    intro h
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 4) hs.continuousOn h
    exact hr ⟨t,⟨by linarith [ht.1],by linarith [ht.2]⟩,he⟩
  apply wallStream_limit_outside flux_continuous band_of_flux zero_mass hs ho
  exact or_iff_not_imp_left.mpr (fun h => le_of_not_gt fun h' => hh ⟨le_of_not_ge h,h'.le⟩)

end HalfPlane

namespace WallExtension
variable {Ω Γ : Set Plane} {d : DiscMap Ω} {c : Chart Ω Γ} (a : WallExtension d c)

theorem real_trace (hw : ∀ t : ℝ, a.F (t,0) ∈ frontier Ω)
    (hi : Function.Injective (fun t : ℝ => a.F (t,0))) {u : Plane → ℝ}
    (ht : ∀ t ∈ Ioo (0:ℝ) 5, u (c.ξ t) = -(∫ y in (0:ℝ)..t, flux y))
    (hz : ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo (0:ℝ) 5 → u x = 0) (r : ℝ) :
    Tendsto (angleStream a.s) (𝓝[upper] (r,0)) (𝓝 (u (a.F (r,0)))) := by
  by_cases hr : r ∈ a.s '' Ioo (0:ℝ) 5
  · obtain ⟨t,h,rfl⟩ := hr
    rw [a.wall t h,ht t h]
    exact wallStream_limit flux_continuous band_of_flux zero_mass a.labels a.increasing h
  have hm : a.F (r,0) ∉ c.ξ '' Ioo (0:ℝ) 5 := by
    rintro ⟨t,h,he⟩
    exact hr ⟨t,h,hi ((a.wall t h).trans he)⟩
  rw [hz _ (hw r) hm]
  exact angle_off a.labels a.increasing hr

end WallExtension
end LocalizedBoundary
