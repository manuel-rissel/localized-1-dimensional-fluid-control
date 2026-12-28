module
public import SingleControl.ConeArcCoordinates

/-! # The scalar trace by smooth extension and the Green identity -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 460000
open Planar.ArcControl Planar.WallData
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {h : Domain Ω Γ}
  {φ : Plane → ℝ} {q : BoundaryData c} {r a : Scalar Ω} {R D : H Ω}

private theorem partial_div {ψ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin 2) (x : Plane) :
    Green.div (fun z => ψ z • (φ z • axis i)) x =
      φ x * fderiv ℝ ψ x (axis i) + gradient φ x i * ψ x := by
  have hd := (hψ.differentiable (by simp) x).hasFDerivAt.smul
    ((hφ.differentiable (by simp) x).hasFDerivAt.smul_const (axis i))
  have he : fderiv ℝ (fun z => ψ z • (φ z • axis i)) x = _ := hd.fderiv
  rw [Green.div,he]
  fin_cases i <;> simp [axis,Spatial.gradient] <;> ring

theorem smooth_green (h : Domain Ω Γ) (hφ : ContDiff ℝ ∞ φ)
    (ho : OnWall c φ) (hq : ⇑q =ᵐ[Inlet.ds c] φ ∘ c.ξ) :
    WallGreen c (read h hφ.continuous) (read h (smooth_gradient hφ).continuous) q := by
  obtain ⟨d,hd⟩ := c.aligned_chart h
  intro i ψ hψ hk
  let Y (x : Plane) := φ x • axis i
  have hm : ∀ y ∉ Icc (1:ℝ) 4, normalDensity d φ i y = 0 :=
    fun y hy => density_off hd ho i y (mt (fun h => label_subset h) hy)
  have hn (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 5) :
      Transit.dot (d.n y 0,d.n y 1) (Y (d.ξ y)) = normalDensity d φ i y / d.rate y := by
    rw [density_eq d φ i hy,eq_div_iff (d.rate_pos y).ne']
    fin_cases i <;> simp [Y,Transit.dot,axis] <;> ring
  have he (x : Plane) (hx : x ∈ frontier Ω) (hs : x ∉ d.ξ '' Icc (1:ℝ) 4) :
      ∃ ρ : Plane → ℝ, ContDiff ℝ ∞ ρ ∧ gradient ρ x ≠ 0 ∧
        (∀ᶠ z in 𝓝 x, z ∈ Ω ↔ ρ z < 0) ∧ fderiv ℝ ρ x (Y x) = 0 := by
    have h₀ := ho x hx (fun hi => hs ((image_mono label_subset) (image_labels hd hi)))
    obtain ⟨ρ,hρ,_,hn',he'⟩ := h.smooth x hx
    exact ⟨ρ,hρ,hn',he',by simp [Y,h₀]⟩
  have hi := Green.formula (domain_whole_wall h) hd.oriented
    (show ContDiff ℝ ∞ Y from hφ.smul contDiff_const)
    (density_continuous d hφ.continuous i) hm hn he ψ hψ hk
  refine Eq.trans ?_ ((hi.trans (density_integral hd ho hφ.continuous i hψ.continuous)).trans ?_)
  · apply integral_congr_ae
    filter_upwards [read_ae h hφ.continuous,read_ae h (smooth_gradient hφ).continuous]
      with x hx hx'
    rw [hx,hx']
    exact (partial_div hφ hψ i x).symm
  · apply integral_congr_ae
    filter_upwards [hq] with y hy
    rw [hy,Function.comp_apply]

theorem WallGreen.change (ha : WallGreen c a D q) (hg : DirichletGraph (r-a) (R-D)) :
    WallGreen c r R q := by
  intro i ψ hψ hk
  let e : Plane → Vec := fun _ => unit i
  have he := hg.zeroTrace (ψ • e) (hψ.smul contDiff_const) hk.smul_right
  have hd (x : Plane) (j : Fin 2) :
      fderiv ℝ (ψ • e) x (axis j) = fderiv ℝ ψ x (axis j) • unit i :=
    congrArg (fun L : Plane →L[ℝ] Vec => L (axis j))
      ((hψ.differentiable (by simp) x).hasFDerivAt.smul_const (unit i)).fderiv
  have hv (x : Plane) : divergence (ψ • e) x = fderiv ℝ ψ x (axis i) := by
    simp [divergence,hd,unit]
  have h₁ : MemLp (fun x => fderiv ℝ ψ x (axis i)) 2 (volume.restrict Ω) :=
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hk.fderiv_apply ℝ (axis i))
  have h₂ : MemLp ψ 2 (volume.restrict Ω) := hψ.continuous.memLp_of_hasCompactSupport hk
  have hi (w : Scalar Ω) (V : H Ω) :
      Integrable (fun x => w x * fderiv ℝ ψ x (axis i) + V x i * ψ x) (volume.restrict Ω) :=
    ((Lp.memLp w).integrable_mul h₁).add (((Lp.memLp V).eval_piLp i).integrable_mul h₂)
  have hj : Integrable (fun x => ⟪(ψ • e) x,(R-D : H Ω) x⟫_ℝ) (volume.restrict Ω) := by
    have hi := ((Lp.memLp (R-D)).eval_piLp i).integrable_mul h₂
    refine hi.congr (Eventually.of_forall fun x => ?_)
    simp [e,unit,real_inner_smul_left,EuclideanSpace.inner_single_left,mul_comm]
  rw [← ha i ψ hψ hk,← sub_eq_zero,← integral_sub (hi r R) (hi a D)]
  refine Eq.trans ?_ (sub_eq_zero.mpr he)
  have hk' : Integrable (fun x => (r-a : Scalar Ω) x * divergence (ψ • e) x)
      (volume.restrict Ω) := by
    simp only [hv]
    exact (Lp.memLp (r-a)).integrable_mul h₁
  rw [sub_neg_eq_add,← integral_add hj hk']
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub R D,Lp.coeFn_sub r a] with x hx hy
  rw [hx,hy]
  simp [hv,e,unit,real_inner_smul_left,EuclideanSpace.inner_single_left]
  ring

/-- A trace specified by a smooth extension modulo the homogeneous
Dirichlet graph gives the full arclength Green identity. -/
theorem green_of_extension (ht : HasTrace h φ r R) (ho : OnWall c φ)
    (hq : ⇑q =ᵐ[Inlet.ds c] φ ∘ c.ξ) : WallGreen c r R q := by
  obtain ⟨u,hu,he,hg⟩ := ht
  have ho' : OnWall c u := fun x hx hx' => (he hx).trans (ho x hx hx')
  refine WallGreen.change (smooth_green h hu ho' ?_) hg
  filter_upwards [hq,ae_restrict_mem (μ := (volume : Measure ℝ))
    (show MeasurableSet (Planar.ArcControl.region c) from
      measurableSet_Ioo.union measurableSet_Ioo)] with y hy hy'
  exact hy.trans (he (c.frontier_mem h
    (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self hy'))).symm
end SingleControl.Cone.Rough
