module

public import Boundary.WallSplit
public import Boundary.Contact
public import Boundary.VelocitySize
public import Boundary.ColdStart

/-!
# The components of a controlled solution

All four scalar equations use the actual drift. The two Dirichlet
solutions carry the same force, so their difference can be approximated
by solving the unforced equation with smooth initial data. The incoming
wall response can then be added without changing the error estimate.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Spatial Set MeasureTheory
open scoped ContDiff

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {w : HarmonicLifts c}

def driftSize (dom : Domain Ω Γ) (m : ℝ → ℝ → ℝ) (o : ℝ → ℝ → Scalar Ω) (δ t : ℝ) : ℝ :=
  δ * (1 + m δ t) + velocitySize (curlVelocity dom (o δ t))

def Parts (l : TraceLifts w) (ν b S δ : ℝ) (F : ℝ → H Ω) (x : X Ω)
    (α β : ℝ → ℝ) (a : Plane → ℝ) (n : ℕ) (u : H Ω) (z v : ℝ → Scalar Ω)
    (D : Drift Ω) (i o : ℝ → Scalar Ω) : Prop :=
  (∃ s : ScalarSegment l ν (b-δ*S) b F x α β, s.graphBound ∧
    (∀ t ∈ Icc 0 S, s.z (fastTime b S δ t) + β (fastTime b S δ t) • l.scalar.value =
      z t + i t - δ⁻¹ • o t) ∧
    (∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), ∀ f : Scalar Ω, ∀ᵐ y ∂volume.restrict Ω,
      D t f y = f y • ((δ • (l.motion α β s.z (fastTime b S δ t)).val 0 : H Ω) y))) ∧
  (∃ G V, WeakDirichlet ν b S δ F D z G ∧ z 0 = curl Ω x ∧
    WeakDirichlet ν b S δ F D v V ∧ v 0 = 0) ∧
  (∃ I, WallPath (δ*ν) S D i I (fun t y => incoming a S n t * l.scalar.ζ y) ∧ i 0 = 0) ∧
  (∃ O, WallPath (δ*ν) S D o O (fun t y => outgoing S n t * l.scalar.ζ y) ∧ o 0 = 0) ∧
  u = curlVelocity w.mean.dom (z S + i S - δ⁻¹ • o S)

variable {l : TraceLifts w} {ν b S δ : ℝ} {F : ℝ → H Ω} {x : X Ω}
  {α β : ℝ → ℝ} {u : H Ω} {z v : ℝ → Scalar Ω}

theorem Matched.parts (hm : Matched l ν b S δ F x α β u z v)
    (hν : 0 < ν) (hS : 0 < S) (hδ : 0 < δ)
    (hf : MemLp F 2 (volume.restrict (Icc 0 b))) (hstart : 0 ≤ b - δ*S)
    {a : Plane → ℝ} {n : ℕ} (hs : IsSchedule Profiles.ρ a S b δ n α β)
    (ha : ContDiff ℝ ∞ a) (hs' : tsupport a ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4)) :
    ∃ D i o, Parts l ν b S δ F x α β a n u z v D i o := by
  obtain ⟨s,hg,hu,D,G,V,hd,hz,hz0,hv,hv0⟩ := hm
  obtain ⟨i,o,I,O,hi,hi0,ho,ho0,he,heS⟩ := s.split_wall hg hs.smooth_left.continuous
    hs.smooth_right.continuous hS hδ hf hd hz hstart hν hz0 hs ha hs'
  refine ⟨D,i,o,⟨s,hg,he,hd⟩,⟨G,V,hz,hz0,hv,hv0⟩,⟨I,hi,hi0⟩,⟨O,ho,ho0⟩,?_⟩
  rw [← heS]
  exact hu.symm

theorem Parts.smooth {a : Plane → ℝ} {n : ℕ} {D : Drift Ω} {i o : ℝ → Scalar Ω}
    (hm : Parts l ν b S δ F x α β a n u z v D i o)
    (hν : 0 < ν) (hS : 0 < S) (hδ : 0 < δ)
    (hf' : MemLp (fun t => F (fastTime b S δ t)) 2 (volume.restrict (Icc 0 S)))
    (q : TestSpace Ω) :
    ∃ h : ℝ → Scalar Ω,
      (∃ W, WallPath (δ*ν) S D (h+i) W (fun t y => incoming a S n t * l.scalar.ζ y) ∧
        (h+i) 0 = q.val) ∧ ‖z S - v S - h S‖ ≤ ‖curl Ω x - q.val‖ := by
  obtain ⟨_,⟨G,V,hz,hz0,hv,hv0⟩,⟨I,hi,hi0⟩,_⟩ := hm
  obtain ⟨h,W,hh,h0,hb⟩ := WeakDirichlet.smooth_start w.mean.dom hz hv hf' hν hδ hS hv0 q
  refine ⟨h,⟨W+I,?_,?_⟩,hz0 ▸ hb⟩
  · simpa only [zero_add] using hh.add hi
  · simp only [Pi.add_apply,h0,hi0,add_zero]

end LocalizedBoundary
