module
public import SingleControl.PoleFlux
public import SingleControl.PoleResidual

/-! # Green's identity with physical arclength and vanishing Dirichlet trace -/

@[expose] public noncomputable section
namespace SingleControl.Pole
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl FlowAnalysis.PlanarHarmonic
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {z : Plane}

open SingleControl.Separate
variable {c : Arcs Ω Γ} {d : Chart Ω (frontier Ω)} {H U : Plane → ℝ}

theorem inlet_labels (hd : c.Aligned d) :
    c.ξ '' Ioo (0:ℝ) c.L ⊆ d.ξ '' Icc (1:ℝ) 4 := by
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨y,hy,rfl⟩ := Separate.inlet_label hs
  exact ⟨y,⟨hy.1.le,by linarith [hy.2]⟩,hd.inlet _ (Ioo_subset_Icc_self hy)⟩

theorem inlet_integral (dom : Domain Ω Γ) (hh : ContDiff ℝ ∞ H)
    (h₀ : ∀ x ∈ frontier Ω, H x = 0)
    (hu : ContDiff ℝ ∞ U) (ho : ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo 0 c.L → U x = 0) :
    (∫ t in Ioo (0:ℝ) c.L,U (c.ξ t) * wallD c H t) =
      ∫ x in Ω, H x * coordinateLaplacian U x - U x * coordinateLaplacian H x := by
  obtain ⟨d,hd⟩ := c.aligned_chart dom
  have hf := flux_smooth hh hu
  obtain ⟨q,hq,hk,he⟩ := cutoff dom
  have h := LocalizedBoundary.Green.formula (Wall.whole_wall dom) hd.oriented hf
    (weight_continuous hd hf.continuous h₀ ho)
    (fun y hy => weight_off (fun h => hy ⟨h.1.le,by linarith [h.2]⟩))
    (fun y hy => by rw [weight_point hd h₀ ho hy,mul_div_cancel_left₀ _ (d.rate_pos y).ne'])
    (fun x hx hs => by
      obtain ⟨ρ,hρ,_,hn,he'⟩ := dom.smooth x hx
      have hz := ho x hx (fun hm => hs (inlet_labels hd hm))
      exact ⟨ρ,hρ,hn,he',by simp [flux,h₀ x hx,hz]; exact map_zero _⟩) q hq hk

  rw [← weight_integral c H U]
  refine Eq.trans ?_ (h.symm.trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    dsimp only
    rw [(he _ (d.image hy).1).self_of_nhds,Pi.one_apply,one_mul]
  · apply setIntegral_congr_fun dom.isOpen.measurableSet
    intro x hx
    have hqf : (fun z => q z • flux H U z) =ᶠ[𝓝 x] flux H U := by
      filter_upwards [he x (subset_closure hx)] with y hy
      rw [hy,Pi.one_apply,one_smul]
    have hv : LocalizedBoundary.Green.div (fun z => q z • flux H U z) x =
        LocalizedBoundary.Green.div (flux H U) x := by
      unfold LocalizedBoundary.Green.div
      rw [hqf.fderiv_eq]
    exact hv.trans (Rigidity.green_div hh hu x)

end SingleControl.Pole
