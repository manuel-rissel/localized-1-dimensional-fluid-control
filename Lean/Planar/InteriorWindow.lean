module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Theorem21

/-! # The final time window for the prescribed three-vortex profile -/

@[expose] public noncomputable section
namespace Planar.Interior
open Set Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {Ω Γ ω : Set Plane} {ν T Δ ε : ℝ} {w y : X Ω} {F : ℝ → H Ω}
  {k : ℕ}

namespace Seed

/-- Strong-start endpoints on the shortened clock. The variational
witness is retained so that the free prefix can be attached later. -/
def strongSet (ν T : ℝ) (y : X Ω) (F : ℝ → H Ω) (w : X Ω) : Set (X Ω) :=
  {v | ∃ α, Pulse T α ∧ ∃ s : EnergyVelocity Ω ν T (val Ω y) (load F (val Ω w) α),
    val Ω v = s.U T}

set_option maxHeartbeats 1500000 in
theorem strong_match (dom : Domain Ω Γ)
    (hu : ∀ v : X Ω, circulation v = 0 → v ∈ universal w)
    (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (y : X Ω) (L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k)) (v : X Ω) (hε : 0 < ε) :
    ∃ z ∈ strongSet ν T y F w, ‖z-v‖ < ε ∧ L z = L v := by
  have hi : DenseRange (ContinuousLinearMap.id ℝ (X Ω)) :=
    fun x => subset_closure ⟨x,rfl⟩
  refine Boundary.approximate_and_match (ContinuousLinearMap.id ℝ (X Ω)) hi L (strongSet ν T y F w) ?_ v ε hε
  intro s R r _ η hη
  let K := ↥(closedBall (0 : L.range) r)
  let Z : C(K,X Ω) := ⟨fun p => s + R p,
    continuous_const.add (R.continuous.comp continuous_subtype_val)⟩
  obtain ⟨U,hU,hclose⟩ := (family_dense (K := K) dom hν hT hf y hu).exists_dist_lt Z hη
  obtain ⟨α,hα,hs⟩ := hU
  refine ⟨U,fun p => ⟨α p,hα.pulses p,hs p⟩,fun p => ?_⟩
  rw [dist_comm] at hclose
  have h := (ContinuousMap.dist_lt_iff hη).mp hclose p
  rw [dist_eq_norm] at h
  exact h

theorem shift_control {α : ℝ → ℝ} (ha : Pulse Δ α) (T : ℝ) :
    Control T Δ (fun t => α (t-(T-Δ))) := by
  refine ⟨ha.smooth.comp (contDiff_id.sub contDiff_const),
    ha.compact.comp_homeomorph (Homeomorph.subRight (T-Δ)),?_⟩
  intro t ht
  have hx := ha.support (show t-(T-Δ) ∈ tsupport α from
    tsupport_comp_subset_preimage α (continuous_id.sub continuous_const) ht)
  exact ⟨sub_pos.mp hx.1,by linarith [hx.2]⟩

theorem restore_clock (dom : Domain Ω Γ) {c : Chart Ω Γ} {x : H Ω}
    (hν : 0 < ν) (hd : 0 < Δ) (ht : Δ < T)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hp : Endpoint c ν (T-Δ) x F (fun _ => 0) (fun _ => 0) (val Ω y))
    {z : X Ω} (hz : z ∈ strongSet ν Δ y (fun t => F (T-Δ+t)) w) :
    ∃ α, Control T Δ α ∧
      Endpoint c ν T x (load F (val Ω w) α) (fun _ => 0) (fun _ => 0) (val Ω z) := by
  obtain ⟨α,hα,hh⟩ := hz
  let β (t : ℝ) := α (t-(T-Δ))
  have hb : Control T Δ β := shift_control hα T
  have hβ : Pulse T β := ⟨hb.smooth,hb.compact,
    hb.support.trans (Ioo_subset_Ioo (sub_nonneg.mpr ht.le) le_rfl)⟩
  refine ⟨β,hb,?_⟩
  have he : EqOn F (load F (val Ω w) β) (Ioo 0 (T-Δ)) := by
    intro t h
    have hv : β t = 0 := image_eq_zero_of_notMem_tsupport
      (fun ht => h.2.not_ge (hb.support ht).1.le)
    simp [load,hv]
  have hload : load (fun t => F (T-Δ+t)) (val Ω w) α =
      (fun t => load F (val Ω w) β (T-Δ+t)) := by
    funext t
    simp [load,β]
  rw [hload] at hh
  obtain ⟨s,hs⟩ := hh
  rw [hs]
  exact concatenate dom hν hd ht (load_mem hβ hf _) (past he hp) s

end Seed

/-- The final time window, interior case. The prescribed profile is independent of
the window, the equation data and the observation. -/
theorem interior_window (dom : Domain Ω Γ) (hsub : ω ⊆ Ω)
    {z : Plane} {a : ℝ} (ha : 0 < a) (hω : ∀ x, Profile.sq (x-z) < (3*a)^2 → x ∈ ω)
    (c : Chart Ω Γ) :
    ∃ w : X Ω, (⇑(val Ω w) =ᵐ[volume.restrict Ω] Profile.W a z) ∧
    ∀ ν T Δ : ℝ, 0 < ν → 0 < Δ → Δ < T →
    ∀ x ∈ Solenoidal Ω, ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Icc 0 T)) →
    ∀ k : ℕ, ∀ L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k), ∀ v : X Ω,
      ∀ ε : ℝ, 0 < ε → ∃ α, Control T Δ α ∧ ∃ y : X Ω,
        Endpoint c ν T x (load F (val Ω w) α) (fun _ => 0) (fun _ => 0) (val Ω y) ∧
        ‖y-v‖ < ε ∧ L y = L v := by
  obtain ⟨w,hw,hc⟩ := Profile.jet dom hsub ha hω
  have hu := Passage.all_directions dom hsub ha hω hw hc
  refine ⟨w,hw,?_⟩
  intro ν T Δ hν hd ht x hx F hf k L v ε hε
  obtain ⟨U,hU⟩ := dom.free_prefix c hν (hd.trans ht) x hx F hf
  have hp := hU.2 (T-Δ) ⟨sub_pos.mpr ht,sub_le_self _ hd.le⟩
  obtain ⟨y,hy,h₁,h₂⟩ := Seed.strong_match dom hu hν hd (Free.shift_force hf hd.le ht.le)
    (U (T-Δ)) L v hε
  obtain ⟨α,hα,h⟩ := Seed.restore_clock dom hν hd ht hf hp hy
  exact ⟨α,hα,y,h,h₁,h₂⟩

end Planar.Interior
