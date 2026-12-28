module

public import Boundary.ControlledScalar
public import Boundary.WallSolve
public import Boundary.WallBound
public import Boundary.SplitSignal

/-!
# Separating the incoming and reversal contributions

With the drift fixed, solve twice with zero initial data. The difference
between the prescribed wall response and the weighted sum of these two
solutions has zero trace and zero initial data. The maximum principle
therefore identifies the two throughout the control interval.
-/
@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial Filter MeasureTheory
open scoped ContDiff

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {w : HarmonicLifts c}
  {l : TraceLifts w} {ν b S δ : ℝ} {F : ℝ → H Ω} {x : X Ω} {α β : ℝ → ℝ}
  {D : ℝ → Scalar Ω →L[ℝ] H Ω} {z : ℝ → Scalar Ω} {G : ℝ → H Ω}

theorem ScalarSegment.split_wall (s : ScalarSegment l ν (b-δ*S) b F x α β)
    (hg : s.graphBound) (ha : Continuous α) (hb : Continuous β)
    (hS : 0 < S) (hδ : 0 < δ) (hf : MemLp F 2 (volume.restrict (Icc 0 b)))
    (hd : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), ∀ f : Scalar Ω, ∀ᵐ y ∂volume.restrict Ω,
      D t f y = f y • ((δ • (l.motion α β s.z (fastTime b S δ t)).val 0 : H Ω) y))
    (hz : WeakDirichlet ν b S δ F D z G) (hstart : 0 ≤ b - δ*S)
    (hν : 0 < ν) (hz0 : z 0 = curl Ω x) {a : Plane → ℝ} {n : ℕ}
    (hs : IsSchedule Profiles.ρ a S b δ n α β) (ha' : ContDiff ℝ ∞ a)
    (hs' : tsupport a ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4)) :
    ∃ i o : ℝ → Scalar Ω, ∃ I O : ℝ → H Ω,
      WallPath (δ*ν) S D i I (fun t y => incoming a S n t * l.scalar.ζ y) ∧ i 0 = 0 ∧
      WallPath (δ*ν) S D o O (fun t y => outgoing S n t * l.scalar.ζ y) ∧ o 0 = 0 ∧
      (∀ t ∈ Icc 0 S, s.z (fastTime b S δ t) + β (fastTime b S δ t) • l.scalar.value =
        z t + i t - δ⁻¹ • o t) ∧ s.z b = z S + i S - δ⁻¹ • o S := by
  obtain ⟨W,p⟩ := s.remove_bulk hg ha hb hS hδ hf hd hz hstart
  have hk := mul_pos hδ hν
  obtain ⟨i,I,hi,hi0⟩ := w.mean.dom.wall_solution l.scalar hk hS D p.bound p.drift
    (incoming_smooth ha' S n) (incoming_zero hs' n) 0
  obtain ⟨o,O,ho,ho0⟩ := w.mean.dom.wall_solution l.scalar hk hS D p.bound p.drift
    (outgoing_smooth S n) (outgoing_zero S n) 0
  have h0 : β (b-δ*S) = 0 := by
    simpa [fastTime,incoming_zero hs' n,outgoing_zero S n] using
      hs.split_signal hs' hS hδ 0 ⟨le_rfl,hS.le⟩
  have he := signal_at_exit hb hs.support_right
  have hp := p.sub (hi.sub (ho.smul δ⁻¹))
  let Y := ((fun t => s.z (fastTime b S δ t) + β (fastTime b S δ t) • l.scalar.value) - z) -
    (i - δ⁻¹ • o)
  have hinit : Y 0 = 0 := by simp [Y,fastTime,hi0,ho0,h0,s.initial,hz0]
  have hinit' : ∀ᵐ y ∂volume.restrict Ω, Y 0 y = 0 := by
    rw [hinit]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict Ω)
  have eq (t : ℝ) (ht : t ∈ Icc 0 S) :
      s.z (fastTime b S δ t) + β (fastTime b S δ t) • l.scalar.value =
        z t + i t - δ⁻¹ • o t := by
    have hzero : Y t = 0 := by
      apply hp.zero w.mean.dom hk.le hinit' _ ht
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      intro y _
      rw [hs.split_signal hs' hS hδ r hr]
      ring
    simp only [Y,Pi.sub_apply,Pi.smul_apply] at hzero
    rw [← sub_eq_zero]
    convert hzero using 1
    abel
  refine ⟨i,o,I,O,hi,hi0,ho,ho0,eq,?_⟩
  simpa [fastTime,he] using eq S ⟨hS.le,le_rfl⟩

end LocalizedBoundary
