module
public import SingleControl.PeriodicExtraInvariance
public import Planar.ContinuousControls.Embedded

/-! # The periodic cell in a freely chosen orthogonal frame -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicExtra
open Set Filter Metric Planar.Interior Planar.Interior.TwoDisk
open Planar.Interior.Shifts (disk mem_disk)
open FlowAnalysis.PhysicalStress (divergence)
open FlowAnalysis.GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open scoped ContDiff Topology ComplexConjugate
local notation "P" => ℝ × ℝ
local notation "ℭ" => Complex.equivRealProdCLM.symm
local notation "Frame" => ℂ ≃ₗᵢ[ℝ] ℂ
variable {z y : P} {m n : ℂ} {b R L r κ η D : ℝ} {u A M C : P → P}

open FlowAnalysis ControlFoundations Planar.Dependency Planar.TorusCriterion
open Registry (period period_pos)
open PhysicalObservations (representativeField lift_representativeField)
open ActuatorFormula (radius radius_scale)
variable {a : ℝ}
attribute [local irreducible] TorusSobolev.HasOrder

theorem chart_support (e : Frame) (z : P) (ha : 0 < a) :
    Supported (disk z (3*a)) (moveChart z (push e (cell a))) := by
  have h : Supported (disk 0 (3*a)) (cell a) := (cell_setup ha).whole
  have hm := push_supported e h (by positivity)
  simpa only [map_zero,add_zero] using move_inside hm z

theorem euclidean (x : P) : radius x = ‖ℭ x‖ := by
  rw [radius,Complex.norm_def,Complex.normSq_apply,sq,sq]
  rfl

theorem axes_radius (e : Frame) (x : P) : radius (axes e x) = radius x := by
  rw [euclidean,axes_code,e.norm_map,euclidean]

/-- Extension by zero followed by physical scaling, on the same torus for every frame. -/
def field (e : Frame) (z : P) (ha : 0 < a) :=
  representativeField (wrap (chart_support e z ha))

theorem chart_inside (e : Frame) (ha : 0 < a) (ho : Flat (disk z (3*a)))
    {x : P} (hx : radius x < 3*(period*a)) :
    Registry.lift (field e z ha) (period • z + axes e x) =
      axes e (Planar.Profile.raw (period*a) 0 x) := by
  obtain ⟨x,rfl⟩ : ∃ y : P, period • y = x := ⟨_,smul_inv_smul₀ period_pos.ne' _⟩
  rw [radius_scale,mul_left_comm (3 : ℝ),mul_lt_mul_iff_right₀ period_pos] at hx
  have hm : z + axes e x ∈ disk z (3*a) := by
    rw [mem_disk (by positivity),dist_eq_norm,← map_sub,add_sub_cancel_left,← euclidean,
      axes_radius]
    exact hx
  rw [field,lift_representativeField,PeriodGeometry.rescale_apply,map_smul,← smul_add,
    inv_smul_smul₀ period_pos.ne',(ho.rep (chart_support e z ha)).eq hm]
  change period • push e (cell a) (z + axes e x - z) = _
  rw [add_sub_cancel_left,push_at,← map_smul]
  congr 1
  simpa only [TranslatedInteractions.translate,sub_zero,smul_zero] using cell_physical ha 0 x

theorem chart_properties (e : Frame) (ha : 0 < a) (ho : Flat (disk z (3*a))) :
    Registry.IsSmooth (field e z ha) ∧
    tsupport (field e z ha) ⊆ Registry.toTorus '' disk (period • z) (3*(period*a)) ∧
    HasCompactSupport (field e z ha) ∧
    (∀ x, Registry.divergence (Registry.lift (field e z ha)) x = 0) ∧
    (∫ q, field e z ha q ∂Registry.haar) = 0 := by
  let D := Registry.toTorus '' disk (period • z) (3*(period*a))
  let h := chart_support e z ha
  have hs : tsupport (onTorus (wrap h)) ⊆ (PeriodGeometry.torusScale period_pos) ⁻¹' D := by
    rw [show D = _ from (Planar.ContinuousControls.embedded_image z a).symm]
    exact fun q hq => mem_image_of_mem _ ((ho.rep h).supp hq)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := PulseFamilies.profiles_of_pair («ω» := D)
    (fun _ : Fin 2 => wrap h) (fun _ => hs) (fun _ => wrap_sol h) (fun _ => wrap_mean h)
  exact ⟨h₁ 0,h₂ 0,h₃ 0,h₄ 0,h₅ 0⟩

theorem chart_nonzero (e : Frame) (ha : 0 < a) (ho : Flat (disk z (3*a))) :
    Registry.toL2 (field e z ha) ≠ 0 := by
  intro hz
  rw [field,PhysicalObservations.toL2_representativeField,
    ← PhysicalObservations.realization_realize 0] at hz
  have h₀ : wrap (chart_support e z ha) = 0 := by
    apply RealSmoothSobolev.realize_injective 0
    apply TerminalSmoothing.realization_injective 0
    rw [map_zero,map_zero,hz]
  have hp := mul_pos period_pos ha
  have hx : radius (Planar.Profile.c (period*a)) < 3*(period*a) := by
    simp only [radius,Planar.Profile.c,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq hp.le]
    linarith
  have h := chart_inside e ha ho hx
  rw [field,lift_representativeField,PeriodGeometry.rescale_apply,h₀] at h
  change period • (0 : P) = _ at h
  rw [smul_zero] at h
  have he := (axes e).injective ((map_zero (axes e)).trans h)
  apply Planar.Profile.nonzero hp 0
  rw [Planar.Profile.W,Function.comp_apply,zero_add,← he,map_zero]

end SingleControl.PeriodicExtra
