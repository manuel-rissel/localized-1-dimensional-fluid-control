module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.DiskControl.Jumps
public import Planar.InteriorPhysical

/-! # Theorem 4.2 for locally saturating families in a bounded domain -/

@[expose] public noncomputable section
namespace Planar.Interior.DiskControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Multiple
open Seed (Advance)
variable {K : Type} [MetricSpace K] [CompactSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : C(K,X Ω)} {ν T b : ℝ} {F : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
open Passage
open WallEvolution (state)
variable {U V : Data Ω} {dom : Domain Ω Γ} {L : Solenoidal Ω →L[ℝ] ℝ}
  {δ : ℝ} {X₀ : C(K,X Ω)}

/-- The zero-circulation range theorem. On a disk the moment classification suffices, even
when all imposed profiles have zero angular momentum. The conclusion
holds for arbitrary continuous families of initial states. -/
theorem disk_dense (dom : Domain Ω Γ) {o : Plane} (ho : diskAt Ω o)
    (hm : MomentForm (universal w)) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (y : C(K,X Ω)) : Dense (family K ν T y F w) := by
  apply strong dom hν hT hf
  intro b hb Y
  have hg := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hb.2.le))
  by_cases hn : space (universal w) = ⊤
  · exact full (universal_le hν hb.1 y hg) (Multiple.nonempty dom hν hb.1 hg y w) hn _
  obtain ⟨L,U,V,h⟩ := pair dom ho hm (universal_closed w) hn
  exact energy_full h hν hb.1 hg y _

/-- Compact-family density with arbitrary moving initial states. -/
theorem dense_of_moments (dom : Domain Ω Γ) (hm : MomentForm (universal w))
    (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 τ) (y : C(K,X Ω)) :
    Dense (family K ν T y F w) := by
  by_cases hd : ∃ o, diskAt Ω o
  · obtain ⟨o,ho⟩ := hd
    exact disk_dense dom ho hm hν hT hf _
  · exact family_dense dom hν hT hf y
      (eliminate_moment _ (universal_closed w) hm fun o ho => (hd ⟨o,ho⟩).elim)

theorem every_direction (dom : Domain Ω Γ) (hm : MomentForm (universal w)) :
    universal w = ⊤ := by
  refine top_unique ?_
  intro z _ ν T hν hT F hf K _ _ y U _ A
  exact dense_of_moments dom hm hν hT hf y _

end Planar.Interior.DiskControl

namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open WallEvolution
variable {Ω Γ : Set Plane} {ι : Type} [Fintype ι] {w : ι → X Ω}

/-- Theorem 4.2 for bounded domains with control in any prescribed final interval.
The input profiles can be any admissible smooth velocities. -/
theorem bounded_control_of_saturation (dom : Domain Ω Γ) (c : Chart Ω Γ)
    (hw : ∀ i, curl Ω (w i) ∈ TestSpace Ω)
    (hs : LocallySaturating dom (range w)) : Multiple.Controls c w := by
  apply Multiple.control_of_dense dom c
  rw [DiskControl.every_direction dom (obstruction hw hs)]
  exact fun _ _ => Submodule.mem_top

/-- Physical formulation of the same theorem, using only the conditions
on a stationary wall and one scalar control per profile. -/
theorem interior_family (dom : Domain Ω Γ)
    (hw : ∀ i, curl Ω (w i) ∈ TestSpace Ω) (hs : LocallySaturating dom (range w))
    {ν T Δ : ℝ} (hν : 0 < ν) (hd : 0 < Δ) (ht : Δ < T)
    (x : H Ω) (hx : x ∈ Solenoidal Ω)
    (F : ℝ → H Ω) (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    {k : ℕ} (L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k)) (v : X Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ α, (∀ i, Control T Δ (α i)) ∧
      ∃ s : InteriorFlow Ω ν T (Multiple.drive F w α), s.U 0 = x ∧
      ∃ y : X Ω, s.U T = val Ω y ∧ ‖y-v‖ < ε ∧ L y = L v := by
  obtain ⟨c⟩ := dom.chart
  obtain ⟨α,hα,y,⟨s,hi,hy⟩,he,hl⟩ :=
    bounded_control_of_saturation dom c hw hs ν T Δ hν hd ht x hx F hf k L v ε hε
  refine ⟨α,hα,⟨s.U,s.u,s.ω,s.Dω,s.continuous,s.energy,s.value,s.curl,
    s.curl_continuous,s.curl_energy,s.momentum,?_,?_⟩,hi,y,hy,he,hl⟩
  · exact fun t ht => (normalTrace_zero_iff c _).mp (s.normal t ht)
  · filter_upwards [s.vorticity] with t ht
    intro i q hq hk
    simpa using ht i q hq hk

end Planar.Interior
