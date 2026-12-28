module
public import Boundary.GreenPatch
public import Boundary.Piola
public import Boundary.HarmonicPair

/-!
# Flux in the arclength coordinate

On a patch meeting the controlled arc, the second coordinate of the
flattening map is the original label. Thus the tangent to its inverse
has length L. This cancels the factor 1/L in each prescribed flux.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary.Green
open Set Spatial Filter MeasureTheory
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {X : Plane → Plane} {g : ℝ → ℝ}

theorem Patch.arc_flux (p : Patch Ω)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (hc : ∀ x ∈ p.U, x ∈ frontier Ω → (p.F x).1 = 0 ∧ (p.F x).2 ∈ Ioo (0:ℝ) 5 ∧
      c.ξ (p.F x).2 = x)
    (hf : ∀ y ∈ Ioo (0:ℝ) 5, Transit.dot (c.n y 0,c.n y 1) (X (c.ξ y)) = g y / c.rate y)
    {q : Plane → ℝ} (hs : tsupport q ⊆ p.U) :
    (∫ y : ℝ, (p.V.indicator (piola p.B (fun z => q z • X z)) (0,y)).1) =
      ∫ y in Ioo (0:ℝ) 5, q (c.ξ y) * g y := by
  have he (y : ℝ) (hy : (0,y) ∈ p.V) : y ∈ Ioo (0:ℝ) 5 ∧ c.ξ y = p.B (0,y) := by
    have hh := (hc _ (p.back hy) (p.wall _ hy rfl)).2
    rw [p.right hy] at hh
    exact hh
  rw [← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases hy : (0,y) ∈ p.V
  · obtain ⟨hy',hey⟩ := he y hy
    rw [indicator_of_mem hy,indicator_of_mem hy']
    have hb : HasDerivAt (fun t : ℝ => ((0:ℝ),t)) (0,1) y :=
      (hasDerivAt_const y (0:ℝ)).prodMk (hasDerivAt_id' y)
    have heq : c.ξ =ᶠ[𝓝 y] (fun t => p.B (0,t)) := by
      filter_upwards [hb.continuousAt.eventually (p.openV.eventually_mem hy)] with t ht'
      exact (he t ht').2
    have hd := ((p.smoothB.differentiable (by simp) (0,y)).hasFDerivAt.comp_hasDerivAt y hb)
    have hv : deriv c.ξ y = fderiv ℝ p.B (0,y) (0,1) :=
      (hd.congr_of_eventuallyEq heq).deriv
    have h₀ := congrArg (fun v : Vec => v 0) (ht y hy')
    have h₁ := congrArg (fun v : Vec => v 1) (ht y hy')
    simp [vector] at h₀ h₁
    have hn := (eq_div_iff (c.rate_pos y).ne').mp (hf _ hy')
    simp [Transit.dot] at hn
    simp only [piola,← hv,← hey,h₀,h₁,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    rw [← hn]
    ring
  · rw [indicator_of_notMem hy]
    by_cases hy' : y ∈ Ioo (0:ℝ) 5
    · rw [indicator_of_mem hy']
      have hz : q (c.ξ y) = 0 := by
        by_contra hn
        have hh := hs (subset_tsupport q hn)
        obtain ⟨h₀,hm,he'⟩ := hc _ hh (c.wall (c.image hy'))
        have hF : p.F (c.ξ y) = (0,y) := Prod.ext h₀ (c.inj hm hy' he')
        exact hy (hF ▸ p.forward hh)
      rw [hz,zero_mul]
      rfl
    · rw [indicator_of_notMem hy']
      rfl

end LocalizedBoundary.Green
