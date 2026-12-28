module

public import Planar.Multiple.Reference

/-! # A reference path and its restrictions on the physical clock -/

@[expose] public noncomputable section
namespace Planar.Interior.Multiple
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : X Ω} {α : K → ι → ℝ → ℝ}
set_option maxHeartbeats 1500000

open Passage
open Seed (Advance)
variable {s t r : ℝ} {v u z : X Ω} {a : EnergyVelocity Ω ν T (val Ω v) F}

/-- The physical free evolution, including a zero-length interval. -/
def Link (ν : ℝ) (F : ℝ → H Ω) (s t : ℝ) (u v : X Ω) : Prop :=
  if s = t then u = v else Advance ν F s t u v

theorem Link.positive (h : s < t) : Link ν F s t u v ↔ Advance ν F s t u v := by
  rw [Link,ite_eq_right h.ne]

theorem Link.zero : Link ν F s s u v ↔ u = v := by simp [Link]

theorem Link.unique (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hu : Link ν F s t u v) (hz : Link ν F s t u z) : v = z := by
  rcases hst.eq_or_lt with rfl | h
  · exact (Link.zero.mp hu).symm.trans (Link.zero.mp hz)
  obtain ⟨a,ha⟩ := (Link.positive h).mp hu
  obtain ⟨b,hb⟩ := (Link.positive h).mp hz
  have ht' := (a.unique b dom hν (shift_force hs h.le ht hf)).1
    (show t-s ∈ Icc (0:ℝ) (t-s) from ⟨sub_nonneg.mpr h.le,le_rfl⟩)
  exact val_injective dom.isOpen (ha.trans (ht'.trans hb.symm))

theorem Link.shift (d : ℝ) : Link ν (fun t => F (d+t)) (s-d) (t-d) u v ↔ Link ν F s t u v := by
  unfold Link Advance
  simp only [sub_left_inj]
  rw [sub_sub_sub_cancel_right,show (fun r => F (d+(s-d+r))) = (fun r => F (s+r)) by
      funext r; rw [← add_assoc,add_sub_cancel]]

/-- A single free solution controls the effect of changing the initial
state at any later start time. -/
structure Reference (ν : ℝ) (F : ℝ → H Ω) (s T : ℝ) (u : X Ω)
    (W : ℝ → X Ω) : Prop where
  start : W s = u
  cont : ContinuousOn W (Icc s T)
  leg : ∀ r t, s ≤ r → r ≤ t → t ≤ T → Link ν F r t (W r) (W t)
  bound : ∃ C : ℝ, ∀ r t, s ≤ r → r ≤ t → t ≤ T → ∀ v z, Link ν F r t v z →
    dist (curl Ω z) (curl Ω (W t))^2 ≤ C * dist (curl Ω v) (curl Ω (W r))^2

theorem base_reference (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hT : 0 < T) (u : X Ω) : ∃ W, Reference ν F 0 T u W := by
  obtain ⟨a⟩ := dom.exists_energy_velocity hT hν _ (val_mem Ω u) _ hf
  obtain ⟨p⟩ := dom.strong_evolution hν T hT u F hf a
  let W := fun t => reconstruction dom.curl_bijective (p.z t)
  have he (t) : curl Ω (W t) = p.z t := curl_reconstruction _ _
  refine ⟨W,val_injective dom.isOpen ((p.recover dom 0 ⟨le_rfl,hT.le⟩).trans a.initial),
    (reconstruction dom.curl_bijective).continuous.comp_continuousOn p.continuous,?_,?_⟩
  · intro r t hr hrt ht
    rcases hrt.eq_or_lt with rfl|hrt
    · exact Link.zero.mpr rfl
    obtain ⟨b,q,hq⟩ := reference dom hν hf p hr hrt ht
    refine (Link.positive hrt).mpr ⟨b,?_⟩
    have hδ : t-r ∈ Icc (0:ℝ) (t-r) := ⟨sub_nonneg.mpr hrt.le,le_rfl⟩
    have h := q.recover dom _ hδ
    rw [hq _ hδ,add_sub_cancel] at h
    exact h
  · obtain ⟨C,hc⟩ := reference_bound dom hν hf p
    refine ⟨max 1 C,?_⟩
    intro r t hr hrt ht v z h
    rcases hrt.eq_or_lt with rfl|hrt
    · rw [← Link.zero.mp h]
      exact le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _)
    rw [he,he]
    exact (hc _ _ hr hrt ht _ _ ((Link.positive hrt).mp h)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

theorem make_reference (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hs : 0 ≤ s) (hst : s < T) (u : X Ω) : ∃ W, Reference ν F s T u W := by
  obtain ⟨W,h⟩ := base_reference dom hν (shift_force hs hst.le le_rfl hf) (sub_pos.mpr hst) u
  have hi : MapsTo (fun r => r-s) (Icc s T) (Icc 0 (T-s)) :=
    fun _ hr => ⟨sub_nonneg.mpr hr.1,by linarith [hr.2]⟩
  refine ⟨fun r => W (r-s),by simpa using h.start,
    h.cont.comp (continuous_id.sub continuous_const).continuousOn hi,?_,?_⟩
  · intro r t hr hrt ht
    exact (Link.shift s).mp (h.leg _ _ (sub_nonneg.mpr hr) (by linarith) (by linarith))
  · obtain ⟨C,hc⟩ := h.bound
    exact ⟨C,fun r t hr hrt ht v z h' => hc _ _ (sub_nonneg.mpr hr)
      (by linarith) (by linarith) v z ((Link.shift s).mpr h')⟩

end Planar.Interior.Multiple
