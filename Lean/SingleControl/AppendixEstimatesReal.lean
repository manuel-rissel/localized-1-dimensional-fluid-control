module
public import SingleControl.AppendixEstimatesCayley

/-! The boundary map and divergence at the only pole. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set Metric Filter LocalizedBoundary LocalizedBoundary.Spatial LocalizedBoundary.HalfPlane
open scoped Topology ContDiff
variable {Ω Γ : Set Plane}
open Complex
variable {w : ℂ}

theorem real_bij (hw : ‖w‖ = 1) :
    BijOn (uncayley w) (sphere 0 1 \ {w}) {z : ℂ | z.im = 0} := by
  refine ⟨fun _ hx => circle hw hx.2 (mem_sphere_zero_iff_norm.mp hx.1),?_,?_⟩
  · intro x hx y hy he
    exact (recover hw hx.2).symm.trans ((congrArg (cayley w) he).trans (recover hw hy.2))
  intro z hz
  change z.im = 0 at hz
  have hw₀ : w ≠ 0 := norm_pos_iff.mp (by rw [hw]; norm_num)
  have hd : z + I ≠ 0 := by
    intro h
    have he := congrArg Complex.im h
    simp [hz] at he
  have hn : ‖z-I‖ = ‖z+I‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hp := Complex.sq_norm_sub_sq_re (z+I)
    have hm := Complex.sq_norm_sub_sq_re (z-I)
    simp only [add_re,sub_re,add_im,sub_im,I_re,I_im,add_zero,sub_zero,hz] at hp hm
    linarith
  have he : w - cayley w z = (2 * I * w)/(z+I) := by
    unfold cayley
    field_simp
    ring
  have hne : w - cayley w z ≠ 0 :=
    he.symm ▸ div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hw₀) hd
  refine ⟨cayley w z,⟨mem_sphere_zero_iff_norm.mpr ?_,(sub_ne_zero.mp hne).symm⟩,?_⟩
  · rw [cayley,norm_mul,hw,one_mul,norm_div,hn,div_self (norm_ne_zero_iff.mpr hd)]
  rw [uncayley,← mul_div_assoc,div_eq_iff hne]
  unfold cayley
  field_simp
  ring

theorem pole (hw : ‖w‖ = 1) :
    Tendsto (fun z => ‖uncayley w z‖) (𝓝[≠] w) atTop := by
  have hn : w ≠ 0 := norm_pos_iff.mp (by rw [hw]; norm_num)
  have ha : 0 < ‖w+w‖ := norm_pos_iff.mpr (by rw [← two_mul]; exact mul_ne_zero two_ne_zero hn)
  have h : Tendsto (fun z => w-z) (𝓝[≠] w) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x := w)).sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := w) (s := {w}ᶜ)))
    filter_upwards [self_mem_nhdsWithin] with z hz using sub_ne_zero.mpr (Ne.symm hz)
  have h' : Tendsto (fun z => ‖w+z‖) (𝓝[≠] w) (𝓝 ‖w+w‖) :=
    (continuous_const.add continuous_id).norm.continuousWithinAt
  simp only [uncayley,div_eq_mul_inv,norm_mul,norm_I,one_mul]
  exact h'.pos_mul_atTop ha (tendsto_norm_inv_nhdsNE_zero_atTop.comp h)

end SingleControl.AppendixEstimates
