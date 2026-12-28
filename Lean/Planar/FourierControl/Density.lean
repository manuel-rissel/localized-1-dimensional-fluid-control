module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.Series
public import Planar.FourierControl.Coefficients

/-! # Real trigonometric density in every solenoidal Sobolev space of zero mean -/

@[expose] public noncomputable section
namespace Planar.FourierControl
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.Fourier
open RealSmoothSobolev (SmoothField realize smooth periodic)
open Planar.FourierInteraction
open ControlFoundations.Registry (period period_pos)
open FourierLeray (Frequency Coefficient)
open TorusFourier (fourier TorusL2)
open PhysicalPhaseSpace (solenoidalFields)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open RealSobolevDensity TorusSobolev
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)

/-- The transverse line and the longitudinal line span both components. -/
theorem split_vector {k : Freq} (hk : k ≠ 0) (a : Plane) :
    ∃ b c : ℝ, a = b • tangent k + c • coords k := by
  have h : frequency k ≠ 0 := fun e => hk (by rw [← pair_frequency k,e,pair_zero])
  have hpos := FourierLeray.squaredFrequency_pos _ h
  rw [FourierLeray.squaredFrequency_coordinates] at hpos
  simp only [frequency,Matrix.cons_val_zero,Matrix.cons_val_one] at hpos
  let d : ℝ := (k.1 : ℝ)^2 + (k.2 : ℝ)^2
  have hd : d ≠ 0 := hpos.ne'
  refine ⟨(-a.1*k.2 + a.2*k.1)/d,(a.1*k.1 + a.2*k.2)/d,?_⟩
  apply Prod.ext <;> simp [tangent,coords,turn] <;> field_simp <;> unfold d <;> ring

theorem projected_part {Z : Set Freq} {j : Frequency} (hj : pair j ∈ Z)
    (hne : pair j ≠ 0) (z : Coefficient) :
    project (part j z) ∈ Modes.hull phases Z := by
  obtain ⟨b,c,h⟩ := split_vector hne ((z 0).re,(z 1).re)
  obtain ⟨b',c',h'⟩ := split_vector hne ((z 0).im,(z 1).im)
  rw [part,h,h']
  simp only [map_sub,map_add,map_smul,project_cosine,project_sine,
    project_cosine_longitudinal,project_sine_longitudinal,smul_zero,add_zero]
  apply Submodule.sub_mem
  · exact Submodule.smul_mem _ b (Submodule.subset_span ⟨_,hj,Or.inl rfl⟩)
  · exact Submodule.smul_mem _ b' (Submodule.subset_span ⟨_,hj,Or.inr rfl⟩)

def Supported (Z : Set Freq) (u : TorusL2) : Prop :=
  ∀ j : Frequency, pair j ∉ Z → fourier u j = 0

theorem project_approximation {Z : Set Freq} {u : TorusL2}
    (h : Supported Z u) (hz : TorusFourier.mean u = 0) (S : Finset Frequency) :
    project (smoothApproximation S u) ∈ Modes.hull phases Z := by
  rw [approximation_sum,map_sum]
  apply Submodule.sum_mem
  intro j _
  by_cases he : fourier u j = 0
  · simp [he,part,show ((0:ℝ), (0:ℝ)) = (0 : Plane) from rfl]
  have hj : pair j ∈ Z := by_contra fun hn => he (h j hn)
  apply projected_part hj
  intro hj'
  apply he
  have : j = 0 := by rw [← frequency_pair j,hj',frequency_zero]
  rw [this,TorusFourier.fourier_zero_eq_mean,hz]

/-- Approximation by real solenoidal trigonometric polynomials with the
original support restriction. The closure is in the stated Sobolev norm. -/
theorem supported_dense (m : ℕ) {Z : Set Freq} {u : Sobolev (m:ℝ)}
    (hu : u ∈ strong m) (hs : Supported Z u.val) :
    u ∈ ((Modes.hull phases Z).map (realize m)).topologicalClosure := by
  obtain ⟨v,hv,h0,rfl⟩ := (mem_strong_iff m _).mp hu
  have hr := PhysicalAvailabilityInvariants.isReal_of_mem_smoothStates m
    (PhysicalPhaseSpace.realize_mem_smoothStates m v hv)
  have hz : TorusFourier.mean (realize m v).val = 0 :=
    (PhysicalMean.physicalMean_zero_iff m _ (smooth _) (periodic _)).mp h0
  have ht := ((projection (m:ℝ)).continuous.tendsto _).comp
    (smoothApproximation_tendsto m (realize m v) hr)
  rw [PhysicalPhaseSpace.projection_realize m v hv] at ht
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto ht
  apply Eventually.of_forall
  intro S
  apply Submodule.le_topologicalClosure
  exact ⟨_,project_approximation hs hz S,PhysicalMeanZeroDensity.realize_lerayField m _⟩

theorem all_dense (m : ℕ) (A : Submodule ℝ (Sobolev (m:ℝ)))
    (hc : IsClosed (A : Set (Sobolev (m:ℝ))))
    (h : Modes.hull phases univ ≤ A.comap (realize m)) : strong m ≤ A := by
  intro u hu
  exact Submodule.topologicalClosure_minimal _ (Submodule.map_le_iff_le_comap.mpr h) hc
    (supported_dense m hu (Z := univ) (fun _ hn => (hn trivial).elim))

end Planar.FourierControl
