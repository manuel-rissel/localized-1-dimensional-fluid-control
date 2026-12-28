module
public import SingleControl.HeightTopologyPaths
public import SingleControl.JointSeparation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Open dense height and moment tests for the normalized profiles -/

@[expose] public noncomputable section
namespace SingleControl.HeightTopology
open Set Filter TopologicalSpace Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}

theorem height_fixed_profile (p : Densities c) :
    IsOpen {φ : Signal c | HeightTest p φ} ∧ Dense {φ : Signal c | HeightTest p φ} := by
  refine ⟨(height_open c).preimage (continuous_const.prodMk continuous_id' :
    Continuous (fun φ : Signal c => (p,φ))),?_⟩
  intro φ
  obtain ⟨B,hB,_,h⟩ := height_trace_dense p (signal_trace φ)
  refine vary_trace φ (of_trace hB) ?_
  intro δ hδ
  obtain ⟨a,ha,_,hh⟩ := h δ hδ
  exact ⟨a,ha,hh⟩

theorem height_dense (c : Arcs Ω Γ) : Dense {z : Data c | HeightTest z.1 z.2} :=
  joint_dense (fun p => (height_fixed_profile p).2)

theorem height_closure (p : Densities c) {φ : Signal c} (hn : φ ≠ 0) :
    p ∈ closure {r : Densities c | r.v = p.v ∧ HeightTest r φ} := by
  have hφ := signal_trace φ
  have h₁ (r : Densities c) (ho : Overlap r φ) :
      r ∈ closure {q : Densities c | q.v = r.v ∧ HeightTest q φ} := by
    obtain ⟨g,hg,_,h⟩ := height_variations hφ ho
    exact varied_closure r hg (A := {q | HeightTest q φ}) h
  by_cases ho : Overlap p φ
  · exact h₁ p ho
  have h₂ := varied_closure p contDiff_id (A := {r | Overlap r φ})
    (overlap_variations p hφ (trace_ne hn) ho)
  refine closure_minimal ?_ isClosed_closure h₂
  rintro r ⟨hv,hr⟩
  simpa only [hv] using h₁ r hr

theorem height_fixed_trace {φ : Signal c} (hn : φ ≠ 0) (v : ℝ → ℝ) :
    IsOpen {r : {p : Densities c | p.v = v} | HeightTest r.val φ} ∧
    Dense {r : {p : Densities c | p.v = v} | HeightTest r.val φ} := by
  refine ⟨(height_open c).preimage (continuous_subtype_val.prodMk continuous_const :
    Continuous (fun r : {p : Densities c | p.v = v} => (r.val,φ))),?_⟩
  exact fixed_outlet_dense (A := {p | HeightTest p φ}) (fun p => height_closure p hn) v

/-- The selected trace gives actual simultaneous controls at every
positive viscosity, with no rigidity assumption. -/
theorem height_controls (dom : LocalizedBoundary.Domain Ω Γ) {φ : Signal c}
    (hh : HeightTest p φ) : Reflection.LocalSaturation dom p φ ∧ Reflection.Steering p φ :=
  SignedRealization.height dom (signal_trace φ) hh

theorem continuous_moment (c : Arcs Ω Γ) : Continuous (fun z : Data c => moment z.1 z.2) := by
  let f (z : Data c) (x : ℝ) := (x - c.L/2) * deriv z.1.u x * z.2 x
  have hf : Continuous (Function.uncurry f) :=
    ((continuous_snd.sub continuous_const).mul slope_eval).mul (continuous_fst.snd.eval continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 c.L

theorem moment_open (c : Arcs Ω Γ) : IsOpen {z : Data c | moment z.1 z.2 ≠ 0} :=
  isOpen_ne_fun (continuous_moment c) continuous_const

theorem moment_fixed_profile (p : Densities c) :
    IsOpen {φ : Signal c | moment p φ ≠ 0} ∧ Dense {φ : Signal c | moment p φ ≠ 0} := by
  refine ⟨(moment_open c).preimage (continuous_const.prodMk continuous_id' :
    Continuous (fun φ : Signal c => (p,φ))),?_⟩
  intro φ
  refine vary_trace φ (inlet p) ?_
  intro δ hδ
  obtain ⟨a,ha,_,hh⟩ := arbitrarily_small_perturbation p (signal_trace φ) hδ
  exact ⟨a,ha,hh⟩

theorem moment_dense (c : Arcs Ω Γ) : Dense {z : Data c | moment z.1 z.2 ≠ 0} :=
  joint_dense (fun p => (moment_fixed_profile p).2)

theorem moment_closure (p : Densities c) {φ : Signal c} (hn : φ ≠ 0) :
    p ∈ closure {r : Densities c | r.v = p.v ∧ moment r φ ≠ 0} := by
  obtain ⟨g,hg,h⟩ := vary_density p (signal_trace φ) (trace_ne hn)
  refine varied_closure p hg (A := {r | moment r φ ≠ 0}) ?_
  filter_upwards [h] with a ha
  obtain ⟨hm,r,hv,hu,hh,_⟩ := ha
  exact ⟨hm,r,hv,hu,hh⟩

theorem moment_fixed_trace {φ : Signal c} (hn : φ ≠ 0) (v : ℝ → ℝ) :
    IsOpen {r : {p : Densities c | p.v = v} | moment r.val φ ≠ 0} ∧
    Dense {r : {p : Densities c | p.v = v} | moment r.val φ ≠ 0} := by
  refine ⟨(moment_open c).preimage (continuous_subtype_val.prodMk continuous_const :
    Continuous (fun r : {p : Densities c | p.v = v} => (r.val,φ))),?_⟩
  exact fixed_outlet_dense (A := {p | moment p φ ≠ 0}) (fun p => moment_closure p hn) v

end SingleControl.HeightTopology
