module
public import SingleControl.Cut

/-! # Transport with zero incoming data is a contraction on vorticities -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

structure Passage (Ω : Set Plane) where
  active : Set Plane
  back : Plane → Plane
  meas : MeasurableSet active
  area : MeasurePreserving back volume volume
  stays : MapsTo back active Ω

namespace Passage
variable {Ω : Set Plane} (p : Passage Ω)
local notation "μ" => volume.restrict Ω

def apply (f : Plane → ℝ) := p.active.indicator (f ∘ p.back)

theorem sub : (μ).restrict p.active ≤ volume.restrict (p.back ⁻¹' Ω) :=
  Measure.restrict_mono p.stays Measure.restrict_le_self

theorem mem (ho : IsOpen Ω) {f : Plane → ℝ} (hf : MemLp f 2 μ) :
    MemLp (p.apply f) 2 μ :=
  (memLp_indicator_iff_restrict p.meas).mpr
    ((hf.comp_measurePreserving (p.area.restrict_preimage ho.measurableSet)).mono_measure p.sub)

theorem estimate (ho : IsOpen Ω) (u : Vorticity Ω) :
    eLpNorm (p.apply u) 2 μ ≤ eLpNorm u 2 μ := by
  rw [apply,eLpNorm_indicator_eq_eLpNorm_restrict p.meas]
  exact (eLpNorm_mono_measure _ p.sub).trans_eq
    (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable u)
      (p.area.restrict_preimage ho.measurableSet))

theorem congr (ho : IsOpen Ω) {f g : Plane → ℝ} (he : f =ᵐ[μ] g) :
    p.apply f =ᵐ[μ] p.apply g := by
  have hh := (p.area.restrict_preimage ho.measurableSet).quasiMeasurePreserving.ae_eq_comp he
  have ht : (f ∘ p.back) =ᵐ[(μ).restrict p.active] (g ∘ p.back) :=
    hh.filter_mono (ae_mono p.sub)
  filter_upwards [(ae_restrict_iff' p.meas).mp ht] with x hx
  by_cases h : x ∈ p.active
  · exact (indicator_of_mem h _).trans ((hx h).trans (indicator_of_mem h _).symm)
  · simp [apply,h]

def act (ho : IsOpen Ω) (u : Vorticity Ω) : Vorticity Ω :=
  (p.mem ho (Lp.memLp u)).toLp _

theorem act_ae (ho : IsOpen Ω) (u : Vorticity Ω) : p.act ho u =ᵐ[μ] p.apply u :=
  (p.mem ho (Lp.memLp u)).coeFn_toLp

theorem norm_act (ho : IsOpen Ω) (u : Vorticity Ω) : ‖p.act ho u‖ ≤ ‖u‖ := by
  rw [act,Lp.norm_toLp,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (p.estimate ho u)

def linear (ho : IsOpen Ω) : Vorticity Ω →ₗ[ℝ] Vorticity Ω where
  toFun := p.act ho
  map_add' u v := by
    apply Lp.ext
    refine (p.act_ae ho _).trans ((p.congr ho (Lp.coeFn_add u v)).trans ?_)
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [p.act_ae ho u,p.act_ae ho v] with x hu hv
    rw [Pi.add_apply,hu,hv]
    by_cases hx : x ∈ p.active <;> simp [apply,hx]
  map_smul' r u := by
    apply Lp.ext
    refine (p.act_ae ho _).trans ((p.congr ho (Lp.coeFn_smul r u)).trans ?_)
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [p.act_ae ho u] with x hu
    rw [Pi.smul_apply,hu]
    by_cases hx : x ∈ p.active <;> simp [apply,hx]

def operator (ho : IsOpen Ω) : Vorticity Ω →L[ℝ] Vorticity Ω :=
  (p.linear ho).mkContinuous 1 fun u => (p.norm_act ho u).trans_eq (one_mul _).symm

theorem op_norm (ho : IsOpen Ω) : ‖p.operator ho‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
    (p.norm_act ho u).trans_eq (one_mul _).symm

end Passage
end SingleControl.Cut
