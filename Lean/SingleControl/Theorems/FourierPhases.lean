module
public import SingleControl.Theorems.FourierOdd

/-! # A simultaneous choice of origin for two independent frequencies

An arbitrary linear combination of cosine and sine on one frequency
vanishes at some phase. Choosing two such phases and solving the linear
system makes the full profile a sum of two centred sines.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar Planar.Fourier Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open Planar.FourierInteraction
open ControlFoundations.Registry (period period_pos)
open FourierLeray (Frequency Coefficient)
open TorusFourier (fourier TorusL2)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open PhysicalObservations (representativeField)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder

namespace HalfTurn
open PhysicalTranslation (translate)
local notation "P" => ℝ × ℝ
variable {k l : Freq} {u : SmoothField}

/-- This includes vanishing amplitudes. -/
theorem phase_amplitude (a b : ℝ) :
    ∃ θ c : ℝ, ∀ x : ℝ, a * Real.cos x + b * Real.sin x = c * Real.sin (x - θ) := by
  let f (t : ℝ) := a * Real.cos t + b * Real.sin t
  have h : Continuous f := by unfold f; fun_prop
  have hz : 0 ∈ Set.range f := by
    rcases le_total 0 a with ha|ha
    · apply intermediate_value_univ Real.pi 0 h
      simp [f,ha]
    · apply intermediate_value_univ 0 Real.pi h
      simp [f,ha]
  obtain ⟨θ,hθ⟩ := hz
  change a * Real.cos θ + b * Real.sin θ = 0 at hθ
  refine ⟨θ,b * Real.cos θ - a * Real.sin θ,fun x => ?_⟩
  conv_lhs => rw [← sub_add_cancel x θ]
  rw [Real.cos_add,Real.sin_add]
  linear_combination Real.cos (x-θ) * hθ

theorem single_phase (hu : u ∈ Modes.hull phases {k}) :
    ∃ θ a : ℝ, ∀ x : P, u.val x = (a * Real.sin (angle k x - θ)) • tangent k := by
  have he : Modes.fields phases {k} = {phases.cosine k,phases.sine k} := by
    ext v
    simp [Modes.fields]
  rw [Modes.hull,he] at hu
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hu
  obtain ⟨θ,c,h⟩ := phase_amplitude a b
  refine ⟨θ,c,fun x => ?_⟩
  change a • (cosine k (tangent k)).val x + b • (sine k (tangent k)).val x = _
  rw [cosine_apply,sine_apply,smul_smul,smul_smul,← add_smul,h]

/-- The angles use the period 2π in the unit chart. -/
theorem solve_angles (hd : wedge k l ≠ 0) (θ γ : ℝ) :
    ∃ p : P, angle k p = θ ∧ angle l p = γ := by
  let d := (k.1 : ℝ)*l.2 - (k.2 : ℝ)*l.1
  have hn : d ≠ 0 := by
    unfold d
    exact_mod_cast hd
  have hp := period_pos.ne'
  refine ⟨((θ*l.2 - γ*k.2) / (period*d), (k.1*γ - l.1*θ) / (period*d)),?_,?_⟩ <;>
    simp only [angle_apply,phase_apply] <;> field_simp <;> unfold d <;> ring

/-- Both amplitudes are spatial constants. The same translation removes
the phases of both independent frequencies. -/
theorem centred_pair (hu : u ∈ Modes.hull phases (signedPair k l)) (hd : wedge k l ≠ 0) :
    ∃ (p : P) (a b : ℝ), u = translate p (a • phases.sine k + b • phases.sine l) := by
  rw [signed_hull] at hu
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨θ,a,ha⟩ := single_phase hv
  obtain ⟨γ,b,hb⟩ := single_phase hw
  obtain ⟨p,hk,hl⟩ := solve_angles hd θ γ
  refine ⟨p,a,b,Subtype.ext (funext (fun x => ?_))⟩
  change v.val x + w.val x =
    a • (sine k (tangent k)).val (x-p) + b • (sine l (tangent l)).val (x-p)
  rw [ha,hb,sine_apply,sine_apply,smul_smul,smul_smul,map_sub,map_sub,hk,hl]

theorem sine_turn (k : Freq) (p : P) :
    turn p (translate p (phases.sine k)) = translate p (phases.sine k) := by
  apply Subtype.ext
  funext x
  rw [turn_apply,PhysicalTranslation.translate_apply]
  change -(sine k (tangent k)).val (p+p-x-p) = (sine k (tangent k)).val (x-p)
  rw [show p+p-x-p = -(x-p) by abel,sine_apply,sine_apply,map_neg,Real.sin_neg,
    neg_smul,neg_neg]

theorem pair_odd (hu : u ∈ Modes.hull phases (signedPair k l)) (hd : wedge k l ≠ 0) :
    ∃ p : P, turn p u = u := by
  obtain ⟨p,a,b,rfl⟩ := centred_pair hu hd
  exact ⟨p,by simp only [map_add,map_smul,sine_turn]⟩

end HalfTurn
end SingleControl.Theorems
