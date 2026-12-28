module
public import SingleControl.OutletExampleArcs

/-! # Parameterized inlet and outlet of the unit disk -/

@[expose] public noncomputable section
namespace SingleControl.OutletExample
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reflection SingleControl.Invisible
open scoped Topology InnerProductSpace ContDiff Real

theorem circle_gradient (x : Plane) : Spatial.gradient Chart.circle x = (2:ℝ) • vector x := by
  have h (v : Plane) : fderiv ℝ Chart.circle x v = 2*x.1*v.1 + 2*x.2*v.2 := by
    have hf := (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 2).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).pow 2)).sub_const (1:ℝ)
    change HasFDerivAt Chart.circle _ x at hf
    rw [hf.fderiv]
    simp
  ext i
  fin_cases i <;> simp [Spatial.gradient,h,vector]

theorem circle_normal (t : ℝ) :
    vector (point t) = ‖Spatial.gradient Chart.circle (point t)‖⁻¹ •
      Spatial.gradient Chart.circle (point t) := by
  rw [circle_gradient,norm_smul,point_norm,mul_one,Real.norm_of_nonneg (by norm_num),
    smul_smul,inv_mul_cancel₀ (by norm_num),one_smul]

def arcs (θ : ℝ) (hθ : θ ∈ Icc 0 shift) : Arcs Chart.disk (frontier Chart.disk) where
  L := 2*mid
  d := π+mid+θ-halfWidth
  e := π+mid+θ+halfWidth
  pos := mul_pos (by norm_num) mid_pos
  gap := by unfold mid halfWidth; linarith [hθ.1,Real.pi_pos]
  length_pos := by linarith [width_pos]
  ξ := point
  n := vector ∘ point
  smooth := point_smooth
  regular := vectorEquiv.contDiff.comp point_smooth
  inj := by
    apply point_injective.mono
    obtain ⟨ha,hb⟩ := hθ
    unfold shift at hb
    unfold mid halfWidth
    rintro t (⟨ht,ht'⟩|⟨ht,ht'⟩) <;> constructor <;> linarith [Real.pi_pos]
  wall := fun t _ => point_wall t
  oriented := fun t _ => point_deriv t
  normal := fun t _ => ⟨Chart.circle,by unfold Chart.circle; fun_prop,point_circle t,
    Chart.circle_grad _ (point_wall t),Eventually.of_forall Chart.circle_mem,circle_normal t⟩

abbrev left := arcs 0 (left_mem_Icc.mpr shift_pos.le)
abbrev moved := arcs shift (right_mem_Icc.mpr shift_pos.le)

end SingleControl.OutletExample
