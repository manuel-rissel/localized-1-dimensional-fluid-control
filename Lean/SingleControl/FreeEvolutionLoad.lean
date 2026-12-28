module
public import SingleControl.FreeEvolutionPaths
public import SingleControl.TorusEvolutionScale
import Mathlib.Tactic.Linarith

/-! # A common clock for all applied forces -/

@[expose] public noncomputable section
namespace SingleControl.FreeEvolution
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
open Planar.FreeControl
open SingleControl.Reset (Drive)
variable {Ω Γ : Set Plane} {ν T R d s t b l L K : ℝ}
  {x y : H Ω} {F G : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

open TorusEvolution (sample extend extend_isometry sample_tendsto sample_ae extend_ae scaled_time)

def normalize (R s : ℝ) (hν : 0 < ν) (f : Drive Ω T) : Drive Ω R :=
  (ν⁻¹)^2 • sample 0 R s ν⁻¹ (inv_pos.mpr hν) (extend f)

theorem normalize_continuous {P : Type} [TopologicalSpace P] {s v : P → ℝ} {f : P → Drive Ω T}
    (R : ℝ) (hv : Continuous v) (hp : ∀ p, 0 < v p) (hs : Continuous s) (hf : Continuous f) :
    Continuous fun p => normalize R (s p) (hp p) (f p) := by
  have hi := hv.inv₀ (fun p => (hp p).ne')
  apply continuous_iff_continuousAt.mpr
  intro p
  exact ((hi.pow 2).tendsto p).smul (sample_tendsto 0 R (hs.tendsto p) (hi.tendsto p)
    (inv_pos.mpr (hp p)) (fun q => inv_pos.mpr (hp q))
    ((extend_isometry.continuous.comp hf).tendsto p))

theorem normalize_ae (R s : ℝ) (hν : 0 < ν) (f : Drive Ω T) :
    ⇑(normalize R s hν f) =ᵐ[volume.restrict (Icc 0 R)]
      fun t => (ν⁻¹)^2 • ((Icc 0 T).indicator f (s+ν⁻¹*t)) := by
  filter_upwards [Lp.coeFn_smul ((ν⁻¹)^2) (sample 0 R s ν⁻¹ (inv_pos.mpr hν) (extend f)),
    sample_ae 0 R s (inv_pos.mpr hν) (extend f),
    ae_restrict_of_ae ((TorusEvolution.affine_qmp s (inv_pos.mpr hν)).ae (extend_ae f))]
    with t h₁ h₂ h₃
  unfold normalize
  rw [h₁,Pi.smul_apply,h₂,h₃]

theorem restore (hν : 0 < ν) (hs : 0 ≤ s) (he : s+d ≤ T)
    (hR : ν*d ≤ R) (f : Drive Ω T) (hf : ⇑f =ᵐ[τ] F) :
    (fun r => ν^2 • normalize R s hν f (ν*r)) =ᵐ[volume.restrict (Icc 0 d)] fun r => F (s+r) := by
  have hc : Measure.QuasiMeasurePreserving (fun r => ν*r)
      (volume.restrict (Icc 0 d)) (volume.restrict (Icc 0 R)) :=
    (Measure.quasiMeasurePreserving_smul volume hν.ne').restrict (scaled_time hν hR)
  have hu : Measure.QuasiMeasurePreserving (fun r => s+r)
      (volume.restrict (Icc 0 d)) τ :=
    (measurePreserving_add_left volume s).quasiMeasurePreserving.restrict
      (fun r hr => ⟨add_nonneg hs hr.1,by linarith [hr.2]⟩)
  filter_upwards [hc.ae (normalize_ae R s hν f),hu.ae hf,ae_restrict_mem measurableSet_Icc]
    with r hr hp h
  have hm : s+r ∈ Icc 0 T := ⟨add_nonneg hs h.1,by linarith [h.2]⟩
  rw [hr,inv_mul_cancel_left₀ hν.ne',indicator_of_mem hm,smul_smul,← mul_pow,
    mul_inv_cancel₀ hν.ne',one_pow,one_smul,hp]

theorem scaled_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hν : 0 < ν) (hT : 0 ≤ T) (hR : ν*T ≤ R)
    {u : ℝ → E} (hu : MemLp u 2 (volume.restrict (Icc 0 R))) :
    MemLp (fun t => ν • u (ν*t)) 2 τ := by
  have hc : Measure.QuasiMeasurePreserving (fun r => ν*r) τ (volume.restrict (Icc 0 R)) :=
    (Measure.quasiMeasurePreserving_smul volume hν.ne').restrict (scaled_time hν hR)
  apply MemLp.const_smul
  exact (memLp_two_iff_integrable_sq_norm
    (hu.aestronglyMeasurable.comp_quasiMeasurePreserving hc)).mpr
    (TorusEvolution.scaled_integrable hν hT hR (g := fun t => ‖u t‖^2)
      (hu.integrable_norm_pow (by norm_num)))

end SingleControl.FreeEvolution
