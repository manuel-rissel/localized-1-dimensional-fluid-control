module

public import Planar.FreeControl.Vorticity

/-! # Equivalence of (3.4) and (A.6), existence and uniqueness -/

@[expose] public noncomputable section
namespace Planar.FreeControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {dom : Domain Ω Γ} {ν T Δ s b t d : ℝ} {F G : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
local notation "μΩ" => volume.restrict Ω
variable {z y : ℝ → Scalar Ω} {W V A B : ℝ → H Ω} {f a : ℝ → ℝ}
  {z₀ y₀ : Scalar Ω} {M R K C : ℝ}
variable {L P : ℝ → Scalar Ω →L[ℝ] H Ω}
namespace Fields
variable {d e : Fields Ω}

theorem Solves.reduced (p : d.Solves dom ν T F z₀ z W) (h : Valid dom d T) :
    Reduced dom ν T (d.operator dom) (d.load ν F) (z₀-d.g 0) (z-d.g) (W-d.grad) := by
  obtain ⟨B,hB,hb,he⟩ := p.transport
  have ha : (fun r => B r - ν • W r + turnField Ω (F r)) - d.dt =ᵐ[τ]
      reducedFlux dom ν (d.operator dom) (d.load ν F) (z-d.g) (W-d.grad) := by
    filter_upwards [hB,p.trace,ae_restrict_mem measurableSet_Icc] with t ht hg ht'
    have ht₀ : B t = d.transport dom z t := by
      apply Lp.ext
      filter_upwards [ht,h.product ht' hg] with x hh hp using hh.trans hp.symm
    have hs := congrFun (split_flux d dom ν F W z) t
    simp only [Pi.add_apply] at hs
    rw [Pi.sub_apply,ht₀,hs,add_sub_cancel_right]
  have hd := continuous_mem h.time
  refine ⟨?_,p.continuous.sub h.value,p.trace,p.dissipation.sub (continuous_mem h.gradient),
    (hb.sub hd).ae_eq ha,(he.sub h.derivative hb hd).congr_flux ha⟩
  rw [Pi.sub_apply,p.initial]

theorem solves_of_reduced (h : Valid dom d T)
    (p : Reduced dom ν T (d.operator dom) (d.load ν F) (z₀-d.g 0) (z-d.g) (W-d.grad)) :
    d.Solves dom ν T F z₀ z W := by
  have hc := p.path.continuous.add h.value
  have hw := p.path.dissipation.add (continuous_mem h.gradient)
  rw [sub_add_cancel] at hc hw
  refine ⟨sub_left_inj.mp p.initial,hc,hw,p.path.gradient,
    d.transport dom z,?_,?_,?_⟩
  · filter_upwards [p.path.gradient,ae_restrict_mem measurableSet_Icc] with t ht ht'
    exact h.product ht' ht
  · rw [split_flux]
    exact p.path.flux.add (continuous_mem h.time)
  · rw [split_flux]
    have he := flux_add p.path.equation h.derivative p.path.flux (continuous_mem h.time)
    rwa [sub_add_cancel] at he

/-- The inhomogeneous boundary problem (3.4) and the zero-trace
problem (A.6) describe the same class of weak solutions. -/
theorem solves_iff (h : Valid dom d T) :
    d.Solves dom ν T F z₀ z W ↔
      Reduced dom ν T (d.operator dom) (d.load ν F) (z₀-d.g 0) (z-d.g) (W-d.grad) :=
  ⟨fun p => p.reduced h,solves_of_reduced h⟩

theorem Valid.exists_solution (h : Valid dom d T) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (z₀ : Scalar Ω) : ∃ z W, d.Solves dom ν T F z₀ z W := by
  obtain ⟨z,W,p⟩ := exists_reduced dom hν hT h.op (h.load_mem ν hf) (z₀-d.g 0)
  refine ⟨z+d.g,W+d.grad,solves_of_reduced h ?_⟩
  rwa [add_sub_cancel_right,add_sub_cancel_right]

theorem Solves.unique (p : d.Solves dom ν T F z₀ z W)
    (q : d.Solves dom ν T F z₀ y V) (h : Valid dom d T) (hν : 0 < ν) (hT : 0 ≤ T) :
    EqOn z y (Icc 0 T) ∧ W =ᵐ[τ] V := by
  obtain ⟨he,hd⟩ := (p.reduced h).unique (q.reduced h) hν hT h.op
  exact ⟨fun t ht => sub_left_inj.mp (he ht),
    hd.mono fun t ht => sub_left_inj.mp ht⟩

end Fields

end Planar.FreeControl
