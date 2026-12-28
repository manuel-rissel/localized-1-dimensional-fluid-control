module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusCriterion.Evolution
public import Planar.TorusCriterion.Local

/-! # The Euler return property of the available directions -/

@[expose] public noncomputable section
namespace Planar.TorusCriterion
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open ScalarForcing.Coast
open Families ForcedSpace ForcedEvolution

variable {F : SmoothField} {Y W : ℝ → SmoothField} {s S : ℝ}

theorem smooth_at_end (Y : ℝ → SmoothField) (s : ℝ) {u : SmoothField}
    (hu : u ∈ solenoidalFields) : ∃ W, Linearized Y s s W ∧ W s = u := by
  let d := -LinearizedVorticityOperator.mixed (Y s) u
  let W : ℝ → SmoothField := fun t => u + (t-s) • d
  have hi : W s = u := by simp [W]
  refine ⟨W,⟨?_,?_⟩,hi⟩
  · intro t ht
    rw [le_antisymm ht.2 ht.1,hi]
    exact hu
  intro n t ht
  rw [le_antisymm ht.2 ht.1,hi]
  have hd : HasDerivAt (fun t : ℝ => realize n (W t)) (realize n d) s := by
    simp only [W,map_add,map_smul]
    simpa only [one_smul] using
      (((hasDerivAt_id' s).sub_const s).smul_const (realize n d)).const_add (realize n u)
  simpa only [d,map_neg,LinearizedVorticityOperator.realize_mixed] using hd

theorem smooth_between (hy : Driven F S Y) (hs : s ∈ Icc (0:ℝ) S)
    {u : SmoothField} (hu : u ∈ solenoidalFields) : ∃ W, Linearized Y s S W ∧ W s = u := by
  rcases hs.2.eq_or_lt with rfl|hlt
  · exact smooth_at_end Y _ hu
  exact smooth_evolution hy ⟨hs.1,hlt⟩ hu

theorem graph_estimate (hy : Driven F S Y) (hs : s ∈ Icc (0:ℝ) S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y x' y', propagates Y s S x y → propagates Y s S x' y' →
      dist y y' ≤ C * dist x x' := by
  obtain ⟨C,hC,h⟩ := order_one_bound hy hs
  refine ⟨C,hC,?_⟩
  intro x y x' y' hp hp'
  apply hp.bound (fun v => dist v y') (fun v => C * dist v x')
    (continuous_id.dist continuous_const) (continuous_const.mul (continuous_id.dist continuous_const))
  intro W hw
  rw [dist_comm,dist_comm _ x']
  apply hp'.bound (fun v => dist v (realize 1 (W S))) (fun v => C * dist v (realize 1 (W s)))
    (continuous_id.dist continuous_const) (continuous_const.mul (continuous_id.dist continuous_const))
  exact fun U hu => h U W hu hw

theorem smooth_pair (hy : Driven F S Y) (hs : s ∈ Icc (0:ℝ) S)
    {u : SmoothField} (hu : u ∈ solenoidalFields) (hz : physicalMean u = 0) :
    ∃ W, Linearized Y s S W ∧ W s = u ∧ propagates Y s S (realize 1 u) (realize 1 (W S)) := by
  obtain ⟨W,hw,hi⟩ := smooth_between hy hs hu
  have h0 : physicalMean (W s) = 0 := by rw [hi,hz]
  exact ⟨W,hw,hi,subset_closure ⟨W,hw,h0,(mean_transport hy hs hw).trans h0,by rw [hi]⟩⟩

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {ν : ℝ} {D : SmoothFreeEvolution.Data ν} {Q : ℝ → ℝ}
    {e : Evolution C(K,phase 1)}

/-- The periodic Euler return argument in the presence of the prescribed force and its full
mean. The ambient space is the H¹ closure of smooth available shifts. -/
theorem periodic_euler_return (hν : 0 < ν) (H : Model e hν D Q) : Returns (ambient e H.idle) := by
  intro T _ G Y hg _ hy _ h0 he hf s hs x y hp hx
  let A := ambient e H.idle
  have hd := driven hg hy
  obtain ⟨C,hC,hbound⟩ := graph_estimate hd hs
  apply (isClosed_ambient e H.idle).closure_eq.le
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨z,hz,hxz⟩ := Metric.mem_closure_iff.mp
    (show x ∈ closure (((availableSubmodule e H.idle).map (strong 1).subtype) : Set H1) from hx)
    (ε/(C+1)) (by positivity)
  obtain ⟨v,hv,rfl⟩ := hz
  obtain ⟨u,hu,hμ,huv⟩ := (mem_strong_iff 1 _).mp v.property
  have hv' : realize 1 u ∈ A := by rw [huv]; exact (mem_ambient_iff e H.idle v).mpr hv
  obtain ⟨W,hw,hi,hp'⟩ := smooth_pair hd hs hu hμ
  refine ⟨realize 1 (W T),?_,?_⟩
  · have hstart : realize 1 (W (s+0)) ∈ A := by rw [add_zero,hi]; exact hv'
    have hh := forced_mem hν le_rfl H hs.1 hs.2 hd hf h0 he (restrict_linear hw) hstart
    rwa [add_sub_cancel] at hh
  · refine (hbound _ _ _ _ hp hp').trans_lt ?_
    rw [huv,mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      dist_nonneg) ((lt_div_iff₀ (by positivity : 0 < C+1)).mp hxz)

end Planar.TorusCriterion
