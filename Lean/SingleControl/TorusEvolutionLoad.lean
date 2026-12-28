module
public import SingleControl.TorusEvolutionClasses
public import SingleControl.TorusEvolutionContinuous
import Mathlib.Tactic.Linarith

/-! # Scaling and translating the full physical force -/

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

theorem extended_real (F : Load j T) :
    ∀ᵐ t ∂volume, IsReal (forget j (extend F.val t)) := by
  filter_upwards [extend_ae F.val,(ae_restrict_iff' measurableSet_Icc).mp F.property] with t he hr
  rw [he]
  by_cases ht : t ∈ Icc 0 T
  · rw [indicator_of_mem ht]
    exact hr ht
  rw [indicator_of_notMem ht,map_zero]
  intro i
  filter_upwards [Lp.coeFn_zero ℂ 2 haar] with q hq
  change (starRingEnd ℂ) ((0 : Lp ℂ 2 haar) q) = _
  rw [hq,Pi.zero_apply,map_zero]
  exact hq.symm

def normalized (R s : ℝ) (hν : 0 < ν) (F : Load j T) : Load j R := by
  let f := sample 0 R s ν⁻¹ (inv_pos.mpr hν) (extend F.val)
  refine ⟨(ν⁻¹)^2 • f,?_⟩
  filter_upwards [Lp.coeFn_smul ((ν⁻¹)^2) f,sample_ae 0 R s (inv_pos.mpr hν) (extend F.val),
    ae_restrict_of_ae ((affine_qmp s (inv_pos.mpr hν)).ae (extended_real F))]
    with t h₁ h₂ h₃
  rw [h₁,Pi.smul_apply,map_smul]
  change IsReal (_ • forget j (sample 0 R s ν⁻¹ (inv_pos.mpr hν) (extend F.val) t))
  rw [h₂]
  exact real_mul _ h₃

theorem normalized_ae (R s : ℝ) (hν : 0 < ν) (F : Load j T) :
    force (normalized R s hν F) =ᵐ[volume.restrict (Icc 0 R)] fun t =>
      (ν⁻¹)^2 • forget j ((Icc 0 T).indicator F.val (s+ν⁻¹*t)) := by
  let f := sample 0 R s ν⁻¹ (inv_pos.mpr hν) (extend F.val)
  filter_upwards [Lp.coeFn_smul ((ν⁻¹)^2) f,sample_ae 0 R s (inv_pos.mpr hν) (extend F.val),
    ae_restrict_of_ae ((affine_qmp s (inv_pos.mpr hν)).ae (extend_ae F.val))] with t h₁ h₂ h₃
  change forget j (((ν⁻¹)^2 • f) t) = _
  rw [h₁,Pi.smul_apply,map_smul]
  unfold f
  rw [h₂,h₃]

theorem recover_force {d : ℝ} (hν : 0 < ν) (hs : 0 ≤ s) (he : s+d ≤ T)
    (hR : ν*d ≤ R) (F : Load j T) :
    (fun r => ν^2 • force (normalized R s hν F) (ν*r)) =ᵐ[volume.restrict (Icc 0 d)]
      fun r => force F (s+r) := by
  have hc : Measure.QuasiMeasurePreserving (fun r => ν*r)
      (volume.restrict (Icc 0 d)) (volume.restrict (Icc 0 R)) :=
    (Measure.quasiMeasurePreserving_smul volume hν.ne').restrict (scaled_time hν hR)
  filter_upwards [hc.ae (normalized_ae R s hν F),ae_restrict_mem measurableSet_Icc]
    with r hr h
  have hm : s+r ∈ Icc 0 T := ⟨add_nonneg hs h.1,by linarith [h.2]⟩
  rw [hr,inv_mul_cancel_left₀ hν.ne',indicator_of_mem hm,smul_smul,← mul_pow,
    mul_inv_cancel₀ hν.ne',one_pow,one_smul]
  rfl

theorem normalized_continuous {X : Type} [TopologicalSpace X]
    {v u : X → ℝ} {F : X → Load j T} (R : ℝ) (hv : Continuous v) (hp : ∀ x, 0 < v x)
    (hu : Continuous u) (hF : Continuous F) :
    Continuous (fun x => normalized R (u x) (hp x) (F x)) := by
  have hi := hv.inv₀ (fun x => (hp x).ne')
  have hf := extend_isometry.continuous.comp (continuous_subtype_val.comp hF)
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro x
  exact ((hi.pow 2).tendsto x).smul (sample_tendsto 0 R (hu.tendsto x) (hi.tendsto x)
    (inv_pos.mpr (hp x)) (fun y => inv_pos.mpr (hp y)) (hf.tendsto x))

end SingleControl.TorusEvolution
