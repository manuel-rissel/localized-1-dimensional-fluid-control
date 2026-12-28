module
public import SingleControl.TorusEvolutionUnit

/-! # Returning the two solution norms to the physical time interval -/

@[expose] public noncomputable section
namespace SingleControl.TorusEvolution
open Set MeasureTheory Filter FlowAnalysis ControlFoundations ControlFoundations.Registry
open Planar.Extras.TorusData
open scoped Topology
variable {ν T R : ℝ} {j m : ℕ}

open Planar.PeriodicData
open ControlFoundations.SobolevObservations (H forget)
attribute [local irreducible] TorusSobolev.HasOrder
variable {a b s t : ℝ}

variable {P : Type} [MetricSpace P] {v : P → ℝ}

theorem reparam_trace (b T : ℝ) (hv : Continuous v)
    (hm : ∀ p, MapsTo (fun t => v p * t) (Icc b T) (Icc a R))
    {w : P → Trace j a R} (hw : Continuous w) :
    ∃ W : P → Trace j b T, Continuous W ∧
      ∀ p (t : Icc b T), W p t = v p • w p ⟨v p * t,hm p t.property⟩ := by
  let i : P × Icc b T → Icc a R :=
    fun z => ⟨v z.1 * z.2,hm z.1 z.2.property⟩
  have hi : Continuous i :=
    ((hv.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  let G : C(P × Icc b T,H j) := ⟨fun z => v z.1 • w z.1 (i z),
    (hv.comp continuous_fst).smul ((hw.comp continuous_fst).eval hi)⟩
  exact ⟨G.curry,G.curry.continuous,fun _ _ => rfl⟩

theorem reparam_gradient (b T : ℝ) (hv : Continuous v) (hp : ∀ p, 0 < v p)
    (hm : ∀ p, MapsTo (fun t => v p * t) (Icc b T) (Icc a R))
    {w : P → Gradient j a R} (hw : Continuous w) :
    ∃ W : P → Gradient j b T, Continuous W ∧ ∀ p,
      ⇑(W p) =ᵐ[volume.restrict (Icc b T)] fun t => v p • w p (v p*t) := by
  let W := fun p => sample b T 0 (v p) (hp p) (extend (w p))
  have hc : Continuous W := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact sample_tendsto b T tendsto_const_nhds (hv.tendsto p) (hp p) hp
      ((extend_isometry.continuous.comp hw).tendsto p)
  refine ⟨fun p => v p • W p,hv.smul hc,fun p => ?_⟩
  have he : Measure.QuasiMeasurePreserving (fun t => v p*t) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (hp p).ne'
  filter_upwards [Lp.coeFn_smul (v p) (W p),sample_ae b T 0 (hp p) (extend (w p)),
    ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (he.ae (extend_ae (w p)))]
    with t h₁ h₂ ht h₃
  rw [h₁,Pi.smul_apply]
  unfold W
  rw [h₂,zero_add,h₃,indicator_of_mem (hm p ht)]

theorem reparam_paths (b T : ℝ) (hv : Continuous v) (hp : ∀ p, 0 < v p)
    (hm : ∀ p, MapsTo (fun t => v p * t) (Icc b T) (Icc a R))
    {u : P → ℝ → L2} {w : P → Trace j a R} {z : P → Gradient j a R}
    (hw : Continuous w) (hz : Continuous z) (h : ∀ p, Reads (u p) (w p) (z p)) :
    ∃ (W : P → Trace j b T) (Z : P → Gradient j b T), Continuous W ∧ Continuous Z ∧
      ∀ p, Reads (fun t => v p • u p (v p*t)) (W p) (Z p) := by
  obtain ⟨W,hW,he⟩ := reparam_trace b T hv hm hw
  obtain ⟨Z,hZ,hg⟩ := reparam_gradient b T hv hp hm hz
  refine ⟨W,Z,hW,hZ,fun p => ⟨fun t => ?_,?_⟩⟩
  · rw [he,map_smul,(h p).value]
  · have hc : Measure.QuasiMeasurePreserving (fun t => v p*t)
        (volume.restrict (Icc b T)) (volume.restrict (Icc a R)) :=
      (Measure.quasiMeasurePreserving_smul volume (hp p).ne').restrict (hm p)
    filter_upwards [hg p,hc.ae (h p).gradient] with t ht hu
    rw [ht,map_smul,hu]

end SingleControl.TorusEvolution
