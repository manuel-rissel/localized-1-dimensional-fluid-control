module

public import Boundary.SwitchedFlow
public import Boundary.Potential

/-!
# Jacobian of the switched landing map

The first leg transports the tangent and velocity columns of the entrance
map. Changing the displacement label inserts a factor of the cell size.
The two remaining motions preserve the absolute determinant.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary.Switched
open Set Filter MeasureTheory Spatial
open scoped Topology

variable {Ω Γ : Set Plane} {X Y : Plane → Plane} {A d : ℝ}

/-- Joint differentiability and infinitesimal area preservation. -/
structure Motion.Smooth (α : Motion X A) : Prop where
  joint : Differentiable ℝ (fun u : ℝ × Plane => α.move u.1 u.2)
  area : ∀ t z, |(fderiv ℝ (α.move t) z).det| = 1

omit spatialPair in
theorem Motion.Smooth.spatial {α : Motion X A} (h : α.Smooth) (t : ℝ) :
    Differentiable ℝ (α.move t) :=
  h.joint.comp ((differentiable_const t).prodMk differentiable_id)

omit spatialPair in
theorem Motion.Smooth.after {α : Motion X A} (h : α.Smooth) (t : ℝ)
    {q : Plane} {G : Plane → Plane} {b : ℝ}
    (hg : DifferentiableAt ℝ G q ∧ |(fderiv ℝ G q).det| = b) :
    DifferentiableAt ℝ (α.move t ∘ G) q ∧ |(fderiv ℝ (α.move t ∘ G) q).det| = b := by
  refine ⟨(h.spatial t _).comp q hg.1,?_⟩
  rw [fderiv_comp q (h.spatial t _) hg.1]
  change |LinearMap.det ((fderiv ℝ (α.move t) (G q)).toLinearMap.comp
    (fderiv ℝ G q).toLinearMap)| = b
  rw [LinearMap.det_comp,abs_mul]
  change |(fderiv ℝ (α.move t) (G q)).det| * |(fderiv ℝ G q).det| = b
  rw [h.area,hg.2,one_mul]

namespace Pair

omit spatialPair in
theorem wall_derivative (c : Chart Ω Γ) {y : ℝ} (hy : y ∈ Ioc (1:ℝ) 2) :
    HasDerivAt (wall c) (deriv c.ξ y) y := by
  obtain ⟨hl,hu⟩ := hy
  have h : y ∈ Ioo (0:ℝ) 5 := ⟨by linarith, by linarith⟩
  apply ((c.smooth.contDiffAt (isOpen_Ioo.mem_nhds h)).differentiableAt
    (by simp)).hasDerivAt.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show 1/2 < y by linarith),gt_mem_nhds (show y < 3 by linarith)]
    with z hz hz'
  rw [wall,min_eq_right hz'.le,max_eq_right hz.le]

theorem jacobian (p : Pair X Y A) (c : Chart Ω Γ) {d : ℝ}
    (hd : 0 < d) (hα : p.α.Smooth) (hβ : p.β.Smooth)
    (hflux : ∀ y ∈ Ioc (1:ℝ) 2,
      Transit.dot (c.n y 0,c.n y 1) (X (c.ξ y)) = -inlet c y) :
    p.Jacobian c d := by
  rintro ⟨y,x⟩ hq
  have hy : y ∈ Ioc (1:ℝ) 2 := hq.1
  let τ := d*(5/4-x)
  let F (q : Plane) := p.α.move (d*(5/4-q.2)) (wall c q.1)
  suffices h : DifferentiableAt ℝ F (y,x) ∧ |(fderiv ℝ F (y,x)).det| = d * GatePair.f y from
    hα.after (-(d/4)) (hβ.after (-(d/4)) h)
  have hw := wall_derivative c hy
  have ht : DifferentiableAt ℝ (fun q : Plane => d*(5/4-q.2)) (y,x) :=
    (differentiableAt_const _).mul ((differentiableAt_const _).sub differentiableAt_snd)
  have hwall : DifferentiableAt ℝ (fun q : Plane => wall c q.1) (y,x) :=
    DifferentiableAt.comp (g := wall c) (y,x) hw.differentiableAt differentiableAt_fst
  have hf : DifferentiableAt ℝ F (y,x) :=
    hα.joint.differentiableAt.comp (y,x) (ht.prodMk hwall)
  refine ⟨hf,?_⟩
  let B := fderiv ℝ F (y,x)
  let D := fderiv ℝ (p.α.move τ) (wall c y)
  have hs := (hα.spatial τ (wall c y)).hasFDerivAt
  have h₁ : B (1,0) = D (deriv c.ξ y) := by
    have h := hf.hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_id' y).prodMk (hasDerivAt_const y x))
    exact h.unique (hs.comp_hasDerivAt y hw)
  have h₂ : B (0,1) = D ((-d) • X (wall c y)) := by
    have h := hf.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x y).prodMk (hasDerivAt_id' x))
    let s := fun r : ℝ => -d * (r-x)
    have hs' : HasDerivAt s (-d) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).sub_const x).const_mul (-d)
    have hc := (p.α.curve (wall c y) (s x)).scomp x hs'
    have he : p.α.move (s x) (wall c y) = wall c y := by simp [s,p.α.identity]
    rw [he] at hc
    have hp := hs.comp_hasDerivAt_of_eq x hc he.symm
    apply h.unique
    apply hp.congr_of_eventuallyEq
    apply Eventually.of_forall
    intro r
    change p.α.move (d*(5/4-r)) (wall c y) =
      p.α.move τ (p.α.move (s r) (wall c y))
    rw [← p.α.add,show d*(5/4-r) = τ+s r by unfold τ s; ring]
  have hdet : |LinearMap.det D.toLinearMap| = 1 := hα.area _ _
  have ht' : y ∈ Ioo (0:ℝ) 5 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have ha (v w : Plane) : Transit.area w ((-d) • v) = d * Transit.area v w := by
    simp [Transit.area]
    ring
  change |LinearMap.det B.toLinearMap| = d * GatePair.f y
  rw [Transit.det_columns,h₁,h₂,Transit.area_image,abs_mul,hdet,one_mul,
    ha,abs_mul,abs_of_pos hd,wall_eq c y hy,PotentialData.area_chart c ht',
    c.rate_inlet y ⟨hy.1.le,hy.2⟩,PotentialData.normal,hflux y hy,abs_neg,inlet,abs_div,
    abs_of_nonneg (GatePair.f_nonneg y),abs_of_pos c.L_pos,mul_div_cancel₀ _ c.L_pos.ne']

end Pair
end LocalizedBoundary.Switched
