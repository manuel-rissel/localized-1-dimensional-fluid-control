module

public import Planar.WallData.Spatial

/-! # Admissible families for the nonlinear weak equation -/

@[expose] public noncomputable section
namespace Planar.WallData
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Planar.FreeControl
open scoped ENNReal
variable {dom : Domain Ω Γ} {ν T t : ℝ} {F : ℝ → H Ω}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {Q : Type*} [TopologicalSpace Q] {P : Type*} [TopologicalSpace P]

variable {ψ : Plane → ℝ}
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

namespace Data
variable (d : Data Q)

def phi (dom : Domain Ω Γ) (q : Q) (t : ℝ) : ScalarMap dom :=
  restrictTo dom (d.trace q t).continuous

def v (dom : Domain Ω Γ) (q : Q) (t : ℝ) : Lp Vec ⊤ μΩ :=
  sample dom ⊤ (restrictTo dom (stream_smooth (d.smooth q t)).continuous) +
    (biot_infty dom).choose
      (d.phi dom q t - restrictTo dom (lap_smooth (d.smooth q t)).continuous)

def fields (dom : Domain Ω Γ) (q : Q) : Fields Ω where
  toTrace := d.wall dom q
  U t := potential dom (d.smooth q t)
  D t := mulVec Ω (d.v dom q t)
  M t := mulScalar dom (d.phi dom q t)

theorem phi_continuous (dom : Domain Ω Γ) :
    Continuous (fun y : Q × ℝ => d.phi dom y.1 y.2) :=
  joint_restrict dom (fun y : Q × ℝ => (d.trace y.1 y.2).continuous) d.value

theorem v_continuous (dom : Domain Ω Γ) :
    Continuous (fun y : Q × ℝ => d.v dom y.1 y.2) :=
  ((sample dom ⊤).continuous.comp
    (joint_restrict dom (fun y : Q × ℝ => (stream_smooth (d.smooth y.1 y.2)).continuous)
      d.velocity)).add
    ((biot_infty dom).choose.continuous.comp ((d.phi_continuous dom).sub
      (joint_restrict dom (fun y : Q × ℝ => (lap_smooth (d.smooth y.1 y.2)).continuous) d.lap)))

theorem v_ae (dom : Domain Ω Γ) (q : Q) (t : ℝ) :
    ⇑(d.v dom q t) =ᵐ[μΩ]
      ((d.fields dom q).velocity dom (d.fields dom q).g t).val 0 := by
  let A := restrictTo dom (stream_smooth (d.smooth q t)).continuous
  let B := d.phi dom q t - restrictTo dom (lap_smooth (d.smooth q t)).continuous
  have he : ((d.fields dom q).velocity dom (d.fields dom q).g t).val 0 =
      (jet dom (d.smooth q t)).val 0 + curlVelocity dom (sample dom 2 B) := by
    change (jet dom (d.smooth q t)).val 0 -
        curlVelocity dom (read dom (lap_smooth (d.smooth q t)).continuous) +
        curlVelocity dom (sample dom 2 (d.phi dom q t)) = _
    unfold B read
    rw [map_sub,map_sub]
    abel
  rw [he]
  filter_upwards [Lp.coeFn_add (sample dom ⊤ A) ((biot_infty dom).choose B),
    sample_ae dom ⊤ A,(biot_infty dom).choose_spec B,jet_value dom (d.smooth q t),
    Lp.coeFn_add ((jet dom (d.smooth q t)).val 0) (curlVelocity dom (sample dom 2 B)),
    ae_restrict_mem dom.isOpen.measurableSet] with x h₁ h₂ h₃ h₄ h₅ hx
  change (sample dom ⊤ A + (biot_infty dom).choose B) x = _
  rw [h₁,h₅,Pi.add_apply,Pi.add_apply,h₂ hx,h₃,h₄]
  rfl

/-- Construction of the lift and both multipliers for every continuous
family of smooth wall inputs. -/
theorem family (dom : Domain Ω Γ) (T : ℝ) :
    Fields.Family dom (d.fields dom) T := by
  have hd := (mulVec Ω).continuous.comp (d.v_continuous dom)
  have hm := (mulScalar dom).continuous.comp (d.phi_continuous dom)
  refine ⟨?_,d.wall_value dom,d.wall_grad dom,d.wall_time dom,d.potential_continuous dom,
    hd,hm⟩
  intro q
  refine ⟨d.wall_valid dom q T,
    ((d.potential_continuous dom).comp ((continuous_const (y := q)).prodMk continuous_id)).continuousOn,
    (hd.comp ((continuous_const (y := q)).prodMk continuous_id)).continuousOn,
    (hm.comp ((continuous_const (y := q)).prodMk continuous_id)).continuousOn,
    ?_,fun t _ v => mulScalar_ae dom (d.phi dom q t) v⟩
  intro t _ z
  filter_upwards [mulVec_ae (d.v dom q t) z,d.v_ae dom q t] with x hx he
  exact hx.trans (congrArg (fun u => z x • u) he)
end Data

end Planar.WallData
