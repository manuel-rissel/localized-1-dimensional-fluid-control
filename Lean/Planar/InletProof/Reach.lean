module

public import Planar.InletProof.InletProgram
public import Boundary.Main

/-! # Normalized inlet saturation implies approximate and exact endpoint control -/

@[expose] public noncomputable section
namespace Planar.InletProof
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 600000

open Metric
variable [pair : GatePair] {c : Chart Ω Γ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ν T Δ τ : ℝ} {u₀ : H Ω} {F : ℝ → H Ω}

theorem good_cycles (dom : Domain Ω Γ) (flow : SteadyFlow c) (h : Saturating)
    (K : Vorticity Ω →L[ℝ] X Ω) (hτ : τ ∈ Ioo 0 Δ)
    (hT : Δ < T) (hF : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hK : IsCompactOperator ((val Ω).comp K))
    (t : TestSpace Ω) (Q : E →L[ℝ] TestSpace Ω) (r : ℝ) (hr : 0 < r)
    (hq : ∀ p, tsupport (representative Ω (t + Q p)) ⊆ accessible flow)
    (est : ∀ S : ℝ, 0 < S → ∀ a, InflowProgram flow S t Q a →
      ∃ Y : ℕ → E →ᵃ[ℝ] Vorticity Ω,
        ParticleEstimates flow S a Y ∧ ViscousEstimates c ν (T-τ) S u₀ F K a r Y)
    (η : ℝ) (hη : 0 < η) :
    ∃ U : C(closedBall (0 : E) r, H Ω),
      (∀ p, U p ∈ Before c ν T Δ u₀ F τ) ∧
      ∀ p, ‖U p - val Ω (K (t + Q p).val)‖ < η := by
  have hk := dom.bounded.isCompact_closure
  obtain ⟨S,hS,a,hp⟩ := good_program dom flow h t Q hq
  obtain ⟨Y,hy,hv⟩ := est S hS a hp
  refine write_family (ν := ν) hS (sub_pos.mpr (hτ.2.trans hT))
    (sub_le_self T hτ.1.le) hF ((val Ω).comp K) hK
    Y (regularFamily (TestSpace Ω) t Q) (hy.transport dom.isOpen hk dom.nonempty hS hp)
    r hr (Before c ν T Δ u₀ F τ) ?_ η hη
  intro n hn
  obtain ⟨α,β,hs⟩ := hp.schedule flow hS (T-τ) hn
  obtain ⟨U,hu,hb⟩ := hv n hn α β hs
  exact ⟨U,scheduled_before hτ hs hu,fun p => (hb p).compression hk hS.le⟩

theorem write_inlet (dom : Domain Ω Γ) (flow : SteadyFlow c) (h : Saturating)
    (hT : Δ < T) (hF : MemLp F 2 (volume.restrict (Icc 0 T)))
    (P : X Ω →L[ℝ] E)
    (he : EvolutionEstimates flow ν T Δ u₀ F
      (reconstruction dom.curl_bijective).toContinuousLinearMap P)
    (hτ : τ ∈ Ioo 0 Δ) (s : TestSpace Ω) (R : P.range →L[ℝ] TestSpace Ω)
    (r : ℝ) (hr : 0 < r) (η : ℝ) (hη : 0 < η) :
    ∃ U : C(closedBall (0 : P.range) r, H Ω),
      (∀ p, U p ∈ Before c ν T Δ u₀ F τ) ∧
      ∀ p, ‖U p - velocity dom (s + R p)‖ < η := by
  obtain ⟨ha,ht⟩ := accessible_data dom flow h
  obtain ⟨t,Q,hq,hclose⟩ := good_family dom ha inter_subset_left ht s R r _ (half_pos hη)
  have est := he.2 (T-τ) ⟨sub_lt_sub_left hτ.2 T,sub_lt_self T hτ.1⟩ t Q r hr
  obtain ⟨U,hU,hnear⟩ := good_cycles dom flow h _ hτ hT hF dom.compact_velocity
    t Q r hr hq est _ (half_pos hη)
  refine ⟨U,hU,fun p => ?_⟩
  have hn : ‖U p - velocity dom (t + Q p)‖ < η/2 := hnear p
  refine (norm_sub_le_norm_sub_add_norm_sub _ (velocity dom (t + Q p)) _).trans_lt ?_
  exact (add_lt_add hn (hclose p p.property)).trans_eq (add_halves η)

/-- First approximate the target velocities by a regular affine family.
Then choose the common number of reversals. Choose the time compression
last, so large derivatives on a small good patch cause no loss. -/
theorem target (dom : Domain Ω Γ) (flow : SteadyFlow c) (h : Saturating)
    (hΔ : 0 < Δ) (hT : Δ < T) (hF : MemLp F 2 (volume.restrict (Icc 0 T)))
    (P : X Ω →L[ℝ] E)
    (he : EvolutionEstimates flow ν T Δ u₀ F
      (reconstruction dom.curl_bijective).toContinuousLinearMap P) :
    Target c ν T Δ u₀ F P := by
  obtain ⟨free,hf⟩ := he.1
  have hd := dense_reconstruction dom.curl_bijective (TestSpace Ω) (testSpace_dense dom.isOpen)
  intro v ε hε
  refine Boundary.terminal_smoothing _ hd (val Ω) P Δ free _ _ hf.freeEvolution.smoothing
    (Boundary.short_uniform (val Ω) free Δ hΔ hf.short) hf.freeEvolution.join ?_ v ε hε
  intro τ hτ
  exact write_inlet dom flow h hT hF P he hτ

end Planar.InletProof
