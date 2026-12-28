module
public import SingleControl.AppendixEstimatesRow

/-! Inverse curl on measured energy paths, with scalar and gradient
given separately as in the weak vorticity formulation. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates.Wall
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open Planar.WallData (sample sample_ae restrictTo read_ae)
open scoped Topology Interval InnerProductSpace ENNReal
variable {Ω Γ : Set Plane} (dom : Domain Ω Γ)
local notation "ν" => volume.restrict Ω
open SingleControl.Wall.Kinetic SingleControl.DriftCompare
variable {μ : Measure ℝ} {u : ℝ → Scalar Ω} {G : ℝ → H Ω}

theorem graph_path (hu : MemLp u 2 μ) (hg : MemLp G 2 μ)
    (he : ∀ᵐ t ∂μ, Interior (u t) (G t)) :
    ∃ w : ℝ → Graph Ω 1, MemLp w 2 μ ∧ ∀ᵐ t ∂μ, base dom 1 (w t) = u t := by
  obtain ⟨L,hL⟩ := assemble dom
  let P := L.comp (ContinuousLinearMap.inl ℝ (Scalar Ω) (H Ω))
  let Q := L.comp (ContinuousLinearMap.inr ℝ (Scalar Ω) (H Ω))
  refine ⟨_,(P.comp_memLp' hu).add (Q.comp_memLp' hg),?_⟩
  filter_upwards [he] with t ht
  change base dom 1 (L (u t,0) + L (0,G t)) = u t
  rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
  exact hL _ _ ht

theorem physical_reconstruction (hu : MemLp u 2 μ) (hg : MemLp G 2 μ)
    (he : ∀ᵐ t ∂μ, Interior (u t) (G t)) :
    (∀ i, ∃ V : ℝ → Graph Ω 2, MemLp V 2 μ ∧
      ∀ᵐ t ∂μ, base dom 2 (V t) = component Ω i (curlVelocity dom (u t))) ∧
    (∃ W : ℝ → Lp Vec ⊤ ν, MemLp W 2 μ ∧
      ∀ᵐ t ∂μ, ⇑(W t) =ᵐ[ν] ⇑(curlVelocity dom (u t))) := by
  obtain ⟨w,hw,hw'⟩ := graph_path dom hu hg he
  obtain ⟨h,⟨W,hW,hW'⟩⟩ := reconstruction dom hw
  refine ⟨fun i => ?_,⟨W,hW,?_⟩⟩
  · obtain ⟨V,hV,hV'⟩ := h i
    refine ⟨V,hV,?_⟩
    filter_upwards [hw'] with t ht using by rw [hV',ht]
  filter_upwards [hw'] with t ht using by rw [← ht]; exact hW' t

variable {T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem physical_drift (hu : MemLp u 2 τ) (hg : MemLp G 2 τ)
    (he : ∀ᵐ t ∂τ, Interior (u t) (G t))
    {A : ℝ → H Ω} (hA : ∀ᵐ t ∂τ, Sol (A t)) {B : ℝ → Lp Vec ⊤ ν} (hb : MemLp B 2 τ)
    (he' : ∀ᵐ t ∂τ, ⇑(B t) =ᵐ[ν] ⇑(A t)) :
    Admissible T (fun t => A t + curlVelocity dom (u t)) := by
  obtain ⟨w,hw,hw'⟩ := graph_path dom hu hg he
  obtain ⟨h₁,h₂⟩ := full_drift dom hw hA hb he'
  refine ⟨?_,?_⟩
  · rcases h₁ with ⟨V,hV,hV'⟩|⟨V,hV,hV'⟩
    · refine Or.inl ⟨V,hV,?_⟩
      filter_upwards [hV',hw'] with t ht ht' using by rw [← ht']; exact ht
    · refine Or.inr ⟨V,hV,?_⟩
      filter_upwards [hV',hw'] with t ht ht' using by rw [← ht']; exact ht
  filter_upwards [h₂,hw'] with t ht ht' using by rw [← ht']; exact ht

end SingleControl.AppendixEstimates.Wall
