module
public import SingleControl.ImpulseGeneralSegment
public import SingleControl.AppendixWallBalance
import Mathlib.Tactic.Abel

/-! # Subtraction of independently prescribed wall traces on one enlarged slot -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough (time)
open SingleControl.AppendixWall (normalSignal physical_velocity read_sum)
open Planar.WallData (HasTrace read trace_iff)
open scoped ContDiff InnerProductSpace Topology

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {s : Slot} {gap : ℝ}
  {g φ γ : Flow} {z Q R : ℝ → Scalar Ω} {D L H₀ : ℝ → H Ω}

private theorem trace_difference {p q r : Plane → ℝ} {w v u : Scalar Ω} {X₀ Y₀ Z₀ : H Ω}
    (ha : HasTrace dom p w X₀) (hb : HasTrace dom q v Y₀) (hc : HasTrace dom r u Z₀)
    (he : EqOn (q+r) p (frontier Ω)) :
    DirichletGraph (w-u-v) (X₀-Z₀-Y₀) := by
  obtain ⟨b,hs,hm,hn⟩ := hb
  obtain ⟨c,ht,hp,ho⟩ := hc
  have hd : ContDiff ℝ ∞ (b+(1:ℝ) • c) := hs.add (contDiff_const.smul ht)
  have hw : EqOn (b+(1:ℝ) • c) p (frontier Ω) := by
    rw [one_smul]
    intro x hx
    rw [Pi.add_apply,hm hx,hp hx,← he hx,Pi.add_apply]
  have hh := (trace_iff dom hd hw w X₀).mp ha
  obtain ⟨h₁,h₂⟩ := read_sum dom hs ht 1
  rw [h₁,h₂,one_smul,one_smul] at hh
  convert (hh.sub ho).sub hn using 1 <;> abel

private theorem trace_background {p q : Plane → ℝ} {w v : Scalar Ω} {X₀ Y₀ : H Ω}
    (ha : HasTrace dom p w X₀) (hb : HasTrace dom q v Y₀) (he : EqOn q p (frontier Ω)) :
    DirichletGraph (w-v) (X₀-Y₀) := by
  obtain ⟨b,hs,hm,hn⟩ := hb
  have hh := (trace_iff dom hs (hm.trans he) w X₀).mp ha
  convert hh.sub hn using 1 <;> abel

/-- Only the boundary values of the three spatial extensions have to agree. -/
theorem slot_graph (hw : ∀ t ∈ Icc (origin s gap) s.stop,
      EqOn (γ t + SlotEnergy.extend s φ t) (g t) (frontier Ω))
    (hb : ∀ t ∈ Icc (origin s gap) s.stop, HasTrace dom (γ t) (R t) (H₀ t))
    (hp : ∀ᵐ t ∂volume.restrict (Flux.times s.stop s.r), HasTrace dom (φ t) (Q t) (L t))
    (ha : ∀ᵐ t ∂volume.restrict (Icc (origin s gap) s.stop), HasTrace dom (g t) (z t) (D t)) :
    ∀ᵐ v ∂time (span s gap), let t := shift s gap v
                             DirichletGraph (pre s Q z t - R t) (diffusion s L D t - H₀ t) := by
  suffices hh : ∀ᵐ t ∂volume.restrict (Icc (origin s gap) s.stop),
      DirichletGraph (pre s Q z t - R t) (diffusion s L D t - H₀ t) from
    (shift_measure s gap).quasiMeasurePreserving.ae hh
  have hp' := (ae_restrict_iff' (show MeasurableSet (Flux.times s.stop s.r)
    from measurableSet_Icc)).mp hp
  filter_upwards [ha,ae_restrict_of_ae hp',ae_restrict_mem measurableSet_Icc] with t ht hq hi
  have he := hw t hi
  change DirichletGraph (z t - SlotEnergy.extend s Q t - R t)
    (D t - SlotEnergy.extend s L t - H₀ t)
  unfold SlotEnergy.extend at he ⊢
  by_cases hl : t ∈ Flux.times s.stop s.r
  · rw [indicator_of_mem hl] at he
    rw [indicator_of_mem hl,indicator_of_mem hl]
    exact trace_difference ht (hb t hi) (hq hl) he
  rw [indicator_of_notMem hl,add_zero] at he
  rw [indicator_of_notMem hl,indicator_of_notMem hl,sub_zero,sub_zero]
  exact trace_background ht (hb t hi) he

end SingleControl.ImpulseGeneral
