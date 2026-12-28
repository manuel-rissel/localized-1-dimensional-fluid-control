module
public import SingleControl.AppendixEstimatesGraph

/-! The full comparison drift for vorticity in L² in time with values in H¹. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates.Wall
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open Planar.WallData (sample sample_ae restrictTo read_ae)
open scoped Topology Interval InnerProductSpace ENNReal
variable {Ω Γ : Set Plane} (dom : Domain Ω Γ)
local notation "ν" => volume.restrict Ω

theorem reconstruction {μ : Measure ℝ} {w : ℝ → Graph Ω 1} (hw : MemLp w 2 μ) :
    (∀ i, ∃ V : ℝ → Graph Ω 2, MemLp V 2 μ ∧
      ∀ t, base dom 2 (V t) = component Ω i (curlVelocity dom (base dom 1 (w t)))) ∧
    (∃ W : ℝ → Lp Vec ⊤ ν, MemLp W 2 μ ∧
      ∀ t, ⇑(W t) =ᵐ[ν] ⇑(curlVelocity dom (base dom 1 (w t)))) := by
  choose P hP using graph_biot (m := 1) (n := 2) dom (le_refl _)
  obtain ⟨L,hL⟩ := bounded_velocity dom
  exact ⟨fun i => ⟨_,(P i).comp_memLp' hw,fun t => hP i _⟩,
    ⟨_,L.comp_memLp' hw,fun t => hL _⟩⟩

open DriftCompare
variable {T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- The first term can carry the prescribed boundary flux. Its solenoidality
is only tested in the interior, whereas inverse curl has zero normal trace. -/
theorem full_drift {w : ℝ → Graph Ω 1} (hw : MemLp w 2 τ) {A : ℝ → H Ω}
    (hA : ∀ᵐ t ∂τ, Sol (A t)) {B : ℝ → Lp Vec ⊤ ν} (hb : MemLp B 2 τ)
    (he : ∀ᵐ t ∂τ, ⇑(B t) =ᵐ[ν] ⇑(A t)) :
    Admissible T (fun t => A t + curlVelocity dom (base dom 1 (w t))) := by
  obtain ⟨W,hW,hw'⟩ := (reconstruction dom hw).2
  refine ⟨.inr ⟨B+W,hb.add hW,?_⟩,?_⟩
  · filter_upwards [he] with t ht
    exact (Lp.coeFn_add (B t) (W t)).trans
      ((ht.add (hw' t)).trans (Lp.coeFn_add _ _).symm)
  · filter_upwards [hA] with t ht
    intro q h k hs
    rw [inner_add_right,ht q h k hs,zero_add]
    exact val_mem Ω (LocalizedBoundary.Spatial.reconstruction dom.curl_bijective
      (base dom 1 (w t))) q h k

end SingleControl.AppendixEstimates.Wall
