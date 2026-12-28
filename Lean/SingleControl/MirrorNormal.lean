module
public import SingleControl.WallReflectionData
import Planar.WallData.Normal
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Recovering the normal under a geometric reflection

Two distinct unit normals would give a direction pointing strictly inward
at one point and strictly outward at its image. Local defining functions
rule this out without requiring a global defining function.
-/

@[expose] public noncomputable section
namespace SingleControl.Reflection
open LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Set Filter
open Planar.ArcControl
open scoped InnerProductSpace ContDiff Topology
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {S : Mirror} {x y : ℝ}

private theorem sign_along {f : Plane → ℝ} {x v : Plane} (h : ContDiff ℝ ∞ f)
    (hz : f x = 0) (hp : 0 < fderiv ℝ f x v) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < f (x + a • v) := by
  have h₀ : HasDerivAt (fun a : ℝ => x + a • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hd : HasDerivAt (fun a : ℝ => f (x + a • v)) (fderiv ℝ f x v) 0 := by
    simpa only [Function.comp_def,zero_smul,add_zero] using
      ((h.differentiable (by simp) (x + (0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 h₀)
  filter_upwards [hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hp),
    self_mem_nhdsWithin] with a ha hpos
  have ha' : 0 < a⁻¹ * f (x + a • v) := by simpa [hz] using ha
  exact pos_of_mul_pos_right ha' (inv_nonneg.mpr (show 0 < a from hpos).le)

theorem arc_unit (hx : x ∈ Planar.ArcControl.region c) : ‖c.n x‖ = 1 := by
  obtain ⟨ρ,_,_,hn,_,he⟩ := c.normal x ((union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self) hx)
  rw [he,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

private theorem ray (hx : x ∈ Planar.ArcControl.region c) (v : Vec) :
    (⟪v,c.n x⟫_ℝ < 0 → ∀ᶠ a in 𝓝[>] (0:ℝ), c.ξ x + a • vectorEquiv.symm v ∈ Ω) ∧
    (0 < ⟪v,c.n x⟫_ℝ → ∀ᶠ a in 𝓝[>] (0:ℝ), c.ξ x + a • vectorEquiv.symm v ∉ Ω) := by
  obtain ⟨ρ,hρ,hz,hn,hs,he⟩ := c.normal x ((union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self) hx)
  let w := vectorEquiv.symm v
  have hh : ⟪v,c.n x⟫_ℝ = ‖gradient ρ (c.ξ x)‖⁻¹ * fderiv ℝ ρ (c.ξ x) w := by
    rw [he,real_inner_smul_right,← Planar.WallData.gradient_pair]
    rw [show vector w = v from vectorEquiv.apply_symm_apply v]
  have h₀ : Tendsto (fun a : ℝ => c.ξ x + a • w) (𝓝[>] 0) (𝓝 (c.ξ x)) := by
    have h : Continuous (fun a : ℝ => c.ξ x + a • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [hh]
  constructor
  · intro hi
    have hd := neg_of_mul_neg_right hi (inv_nonneg.mpr (norm_nonneg _))
    have hp : 0 < fderiv ℝ (-ρ) (c.ξ x) w := by
      rw [fderiv_neg]
      exact neg_pos.mpr hd
    filter_upwards [sign_along hρ.neg (by simp [hz]) hp,h₀.eventually hs] with a ha he'
    exact he'.mpr (neg_pos.mp ha)
  · intro hi
    have hd := pos_of_mul_pos_right hi (inv_nonneg.mpr (norm_nonneg _))
    filter_upwards [sign_along hρ hz hd,h₀.eventually hs] with a ha he'
    exact fun hm => ha.not_ge (he'.mp hm).le

private theorem inner_difference {u v : Vec} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : v ≠ u) :
    ⟪v-u,u⟫_ℝ < 0 ∧ 0 < ⟪v-u,v⟫_ℝ := by
  have hp := real_inner_self_pos.mpr (sub_ne_zero.mpr hne)
  rw [inner_sub_right,inner_sub_left,inner_sub_left,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,hu,hv,real_inner_comm u v] at hp
  rw [inner_sub_left,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    hu,hv,real_inner_comm u v]
  constructor <;> linarith

theorem normal_image (hm : MapsTo S.act Ω Ω)
    (hx : x ∈ Planar.ArcControl.region c) (hy : y ∈ Planar.ArcControl.region c)
    (hxy : c.ξ y = S.act (c.ξ x)) :
    c.n y = S.L (c.n x) := by
  by_contra hn
  let v := c.n y - S.L (c.n x)
  obtain ⟨h₁,h₂⟩ := inner_difference ((S.L.norm_map _).trans (arc_unit hx)) (arc_unit hy) hn
  have hi : ⟪S.L.symm v,c.n x⟫_ℝ < 0 := by
    rw [← S.L.inner_map_map,S.L.apply_symm_apply]
    exact h₁
  obtain ⟨a,ha,hb⟩ := (((ray hx _).1 hi).and ((ray hy _).2 h₂)).exists
  apply hb
  have he : S.act (c.ξ x + a • vectorEquiv.symm (S.L.symm v)) =
      c.ξ y + a • vectorEquiv.symm v := by
    rw [hxy,Mirror.act,Mirror.act]
    apply vectorEquiv.injective
    simp only [map_add,map_sub,map_smul,vectorEquiv.apply_symm_apply,S.L.apply_symm_apply]
    abel
  exact he ▸ hm ha

end SingleControl.Reflection
