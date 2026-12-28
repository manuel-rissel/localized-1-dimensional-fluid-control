module

public import Planar.Multiple.Density
public import Planar.InteriorWindow

/-! # The endpoint argument with several forcing profiles -/

@[expose] public noncomputable section
namespace Planar.Interior.Multiple
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : X Ω} {α : K → ι → ℝ → ℝ}
set_option maxHeartbeats 1500000

variable {Δ ε : ℝ} {k : ℕ}

/-- Strong-start endpoints on the shortened clock. The variational
witness is retained so that the free prefix can be attached later. -/
def strongSet (ν T : ℝ) (y : X Ω) (F : ℝ → H Ω) (w : ι → X Ω) : Set (X Ω) :=
  {v | ∃ a, (∀ i, Pulse T (a i)) ∧ ∃ s : EnergyVelocity Ω ν T (val Ω y) (drive F w a),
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
  obtain ⟨U,hU,hclose⟩ := (family_dense dom hν hT hf (ContinuousMap.const K y) hu).exists_dist_lt Z hη
  obtain ⟨α,hα,hs⟩ := hU
  refine ⟨U,fun p => ⟨α p,hα.pulses p,hs p⟩,fun p => ?_⟩
  rw [dist_comm] at hclose
  have h := (ContinuousMap.dist_lt_iff hη).mp hclose p
  rw [dist_eq_norm] at h
  exact h

theorem restore_clock (dom : Domain Ω Γ) {c : Chart Ω Γ} {x : H Ω}
    (hν : 0 < ν) (hd : 0 < Δ) (ht : Δ < T)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hp : Endpoint c ν (T-Δ) x F (fun _ => 0) (fun _ => 0) (val Ω y))
    {z : X Ω} (hz : z ∈ strongSet ν Δ y (fun t => F (T-Δ+t)) w) :
    ∃ α, (∀ i, Control T Δ (α i)) ∧
      Endpoint c ν T x (drive F w α) (fun _ => 0) (fun _ => 0) (val Ω z) := by
  obtain ⟨α,hα,hh⟩ := hz
  let β (i : ι) (t : ℝ) := α i (t-(T-Δ))
  have hb (i : ι) : Control T Δ (β i) := Seed.shift_control (hα i) T
  have hβ (i : ι) : Pulse T (β i) := ⟨(hb i).smooth,(hb i).compact,
    (hb i).support.trans (Ioo_subset_Ioo (sub_nonneg.mpr ht.le) le_rfl)⟩
  refine ⟨β,hb,?_⟩
  have he : EqOn F (drive F w β) (Ioo 0 (T-Δ)) := by
    intro t h
    have hv (i : ι) : β i t = 0 := image_eq_zero_of_notMem_tsupport
      (fun ht => h.2.not_ge ((hb i).support ht).1.le)
    simp [drive,hv]
  have hload : drive (fun t => F (T-Δ+t)) w α =
      (fun t => drive F w β (T-Δ+t)) := by
    funext t
    simp [drive,β]
  rw [hload] at hh
  obtain ⟨s,hs⟩ := hh
  rw [hs]
  exact Seed.concatenate dom hν hd ht (drive_mem hβ hf _) (Seed.past he hp) s

/-- Approximation and exact observations with one real coefficient per
profile, supported in any prescribed final interval. -/
def Controls (c : Chart Ω Γ) (w : ι → X Ω) : Prop :=
    ∀ ν T Δ : ℝ, 0 < ν → 0 < Δ → Δ < T →
    ∀ x ∈ Solenoidal Ω, ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Icc 0 T)) →
    ∀ k : ℕ, ∀ L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k), ∀ v : X Ω,
      ∀ ε : ℝ, 0 < ε → ∃ α, (∀ i, Control T Δ (α i)) ∧ ∃ y : X Ω,
        Endpoint c ν T x (drive F w α) (fun _ => 0) (fun _ => 0) (val Ω y) ∧
        ‖y-v‖ < ε ∧ L y = L v

theorem control_of_dense (dom : Domain Ω Γ) (c : Chart Ω Γ)
    (hu : ∀ v : X Ω, circulation v = 0 → v ∈ universal w) : Controls c w := by
  intro ν T Δ hν hd ht x hx F hf k L v ε hε
  obtain ⟨U,hU⟩ := dom.free_prefix c hν (hd.trans ht) x hx F hf
  have hp := hU.2 (T-Δ) ⟨sub_pos.mpr ht,sub_le_self _ hd.le⟩
  obtain ⟨y,hy,h₁,h₂⟩ := strong_match dom hu hν hd (Free.shift_force hf hd.le ht.le)
    (U (T-Δ)) L v hε
  obtain ⟨α,hα,h⟩ := restore_clock dom hν hd ht hf hp hy
  exact ⟨α,hα,y,h,h₁,h₂⟩

end Planar.Interior.Multiple
