module

public import Boundary.CurlPath

/-!
# Restricting the velocity and vorticity together

The velocity, the vorticity and both spatial derivative representatives
can be retained unchanged when the terminal time decreases.
-/

@[expose] public section
namespace LocalizedBoundary.CurlPath
open Set Spatial MeasureTheory
variable {Ω : Set Plane} {ν T : ℝ} {x : H Ω} {F : ℝ → H Ω}

theorem restrict_time {a : EnergyVelocity Ω ν T x F} (p : CurlPath a) {d : ℝ} (hd : d ≤ T) :
    ∃ b : EnergyVelocity Ω ν d x F, b.U = a.U ∧ b.w = a.w ∧
      ∃ q : CurlPath b, q.z = p.z ∧ q.G = p.G := by
  obtain ⟨b,hU,hw⟩ := a.restrict_time hd
  have hs : Icc (0:ℝ) d ⊆ Icc 0 T := Icc_subset_Icc_right hd
  have hμ := Measure.restrict_mono_set (volume : Measure ℝ) hs
  refine ⟨b,hU,hw,{
    z := p.z
    G := p.G
    continuous := p.continuous.mono hs
    value := by rw [hU]; exact fun t ht => p.value t (hs ht)
    strong := by rw [hU]; exact fun t ht => p.strong t (hs ht)
    agrees := by rw [hw]; exact ae_restrict_of_ae_restrict_of_subset hs p.agrees
    gradient := ae_restrict_of_ae_restrict_of_subset hs p.gradient
    dissipation := p.dissipation.mono_measure hμ
    flux := by rw [hw]; exact p.flux.mono_measure hμ
    equation := by rw [hw]; exact fun q t ht => p.equation q t (hs ht)
    },rfl,rfl⟩

end LocalizedBoundary.CurlPath
