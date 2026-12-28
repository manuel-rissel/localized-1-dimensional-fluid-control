module
public import SingleControl.WallReflectionJet

/-! # Transformation of the two Green identities for the wall controls -/

@[expose] public noncomputable section
namespace SingleControl.Reflection
open LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Set Filter
open Planar.ArcControl
open scoped InnerProductSpace ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ : ℝ → ℝ}

namespace Mirror
variable (S : Mirror)


private theorem mix_integral {A : Type} [MeasurableSpace A] {μ : Measure A}
    {f g : A → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (i : Fin 2) :
    S.mix i (∫ x, f x ∂μ) (∫ x, g x ∂μ) = ∫ x, S.mix i (f x) (g x) ∂μ := by
  simp only [mix,smul_eq_mul]
  rw [integral_add (hf.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul]

private theorem arc_integral {τ : ℝ → ℝ}
    (hτ : MeasurePreserving τ (volume.restrict (Planar.ArcControl.region c))
      (volume.restrict (Planar.ArcControl.region c))) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ y in Planar.ArcControl.region c, f (τ y)) = ∫ y in Planar.ArcControl.region c, f y := by
  have hh := integral_map (μ := volume.restrict (Planar.ArcControl.region c))
    hτ.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hτ.map_eq] at hh
  exact hh.symm

private theorem arc_measurable (c : Arcs Ω Γ) : MeasurableSet (Planar.ArcControl.region c) :=
  measurableSet_Ioo.union measurableSet_Ioo

private theorem arc_integrable {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Planar.ArcControl.region c) :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.union isCompact_Icc)).mono_set
    (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem normal_arc (h : Symmetric S p φ) (a : ℝ) {q : Plane → ℝ} (hq : Continuous q) :
    (∫ y in Planar.ArcControl.region c, (q ∘ S.act) (c.ξ y) * (a * (p.v y - p.u y))) =
    ∫ y in Planar.ArcControl.region c, q (c.ξ y) * (a * (p.v y - p.u y)) := by
  obtain ⟨τ,hτ,he⟩ := h.arcs
  have hf : Continuous (fun y => q (c.ξ y) * (a * (p.v y - p.u y))) :=
    (hq.comp c.smooth.continuous).mul
      (continuous_const.mul (p.smooth_v.continuous.sub p.smooth_u.continuous))
  refine Eq.trans ?_ (arc_integral hτ hf)
  apply setIntegral_congr_fun (arc_measurable c)
  intro y hy
  obtain ⟨_,hξ,_,hp,_⟩ := he y hy
  simp only [hξ,hp,Function.comp_apply]

private def arcRow (c : Arcs Ω Γ) (φ : ℝ → ℝ) (a : ℝ) (q : Plane → ℝ)
    (i : Fin 2) (y : ℝ) : ℝ := q (c.ξ y) * c.n y i * (a * φ y)

private theorem arcRow_continuous (c : Arcs Ω Γ) (hφ : Continuous φ) (a : ℝ)
    {q : Plane → ℝ} (hq : Continuous q) (i : Fin 2) :
    Continuous (arcRow c φ a q i) := by
  have hn : Continuous (fun y => c.n y i) :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Vec →L[ℝ] ℝ).continuous.comp c.regular.continuous
  exact ((hq.comp c.smooth.continuous).mul hn).mul (continuous_const.mul hφ)

theorem vorticity_arc (h : Symmetric S p φ) (hφ : Continuous φ) (a : ℝ)
    {q : Plane → ℝ} (hq : Continuous q) (i : Fin 2) :
    -S.mix i
      (∫ y in Planar.ArcControl.region c, (q ∘ S.act) (c.ξ y) * c.n y 0 * (a * φ y))
      (∫ y in Planar.ArcControl.region c, (q ∘ S.act) (c.ξ y) * c.n y 1 * (a * φ y)) =
      ∫ y in Planar.ArcControl.region c, q (c.ξ y) * c.n y i * (a * φ y) := by
  obtain ⟨τ,hτ,he⟩ := h.arcs
  have hf := arcRow_continuous c hφ a (hq.comp S.act_regular.continuous)
  refine Eq.trans (congrArg Neg.neg (S.mix_integral
    (arc_integrable (c := c) (hf 0)) (arc_integrable (hf 1)) i)) ?_
  refine Eq.trans ?_ (arc_integral hτ (arcRow_continuous c hφ a hq i))
  rw [← integral_neg]
  apply setIntegral_congr_fun (arc_measurable c)
  intro y hy
  obtain ⟨_,hξ,hn,_,hs⟩ := he y hy
  simp only [arcRow,hξ,hn,hs,S.coord (c.n y) i,mix,smul_eq_mul,Function.comp_apply]
  ring

private def row (w d : Scalar Ω) (i : Fin 2) (q : Plane → ℝ) (x : Plane) : ℝ :=
  w x * fderiv ℝ q x (axis i) + d x * q x

private theorem row_integrable (w d : Scalar Ω) (i : Fin 2)
    {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q) (hk : HasCompactSupport q) :
    IntegrableOn (row w d i q) Ω := by
  have hf : MemLp (fun x => fderiv ℝ q x (axis i)) 2 (volume.restrict Ω) :=
    ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hk.fderiv_apply ℝ _)
  exact ((Lp.memLp w).integrable_mul hf).add
    ((Lp.memLp d).integrable_mul (hq.continuous.memLp_of_hasCompactSupport (p := 2) hk))

variable (hm : MeasurePreserving S.act (volume.restrict Ω) (volume.restrict Ω))


theorem vorticity_inner (w : Scalar Ω) (D : Fin 2 → Scalar Ω) (i : Fin 2)
    {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q) (hk : HasCompactSupport q) :
    (∫ x in Ω, S.scalar hm w x * fderiv ℝ q x (axis i) + S.gradientPull hm D i x * q x) =
    -S.mix i
      (∫ x in Ω, w x * fderiv ℝ (q ∘ S.act) x (axis 0) + D 0 x * (q ∘ S.act) x)
      (∫ x in Ω, w x * fderiv ℝ (q ∘ S.act) x (axis 1) + D 1 x * (q ∘ S.act) x) := by
  have hi (j : Fin 2) := row_integrable w (D j) j (hq.comp S.act_regular)
    (hk.comp_homeomorph S.spatialMap)
  refine Eq.trans ?_ (congrArg Neg.neg (S.mix_integral (hi 0) (hi 1) i)).symm
  rw [← integral_neg, ← hm.integral_comp S.spatialMap.measurableEmbedding
    (fun x => -S.mix i (row w (D 0) 0 (q ∘ S.act) x) (row w (D 1) 1 (q ∘ S.act) x))]
  apply integral_congr_ae
  filter_upwards [S.scalar_ae hm w,S.gradientPull_ae hm D i] with x hw hd
  have he := S.scalar_reverse_deriv hq (S.act x) i
  rw [S.act_twice] at he
  simp only [row,hw,hd,he,mix,smul_eq_mul,Function.comp_apply,S.act_twice]
  ring


end Mirror
end SingleControl.Reflection
