module
public import SingleControl.HeightTopologyInlets
public import SingleControl.DensityChoice

/-! # The tilted analytic inlet and the standard bump -/

@[expose] public noncomputable section
namespace SingleControl.HeightTopology
open Set Filter TopologicalSpace Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}


open MeasureTheory SingleControl.Wall

theorem analytic_varies (h : AnalyticOnNhd ℝ p.u (Ioo 0 c.L)) : NoPlateau p := by
  intro a b hab hs
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hab
  by_contra hn
  have hh : p.u =ᶠ[𝓝 x] (fun _ => p.u x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact by_contra fun hne => hn ⟨y,hy,x,hx,hne⟩
  have he := h.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Ioo (hs hx) hh
  have h₀ : (0:ℝ) ∈ closure (Ioo 0 c.L) := by
    rw [closure_Ioo c.pos.ne]
    exact ⟨le_rfl,c.pos.le⟩
  have hz : p.u 0 = p.u x := he.closure p.smooth_u.continuous continuous_const h₀
  exact (p.in_pos _ (hs hx)).ne ((p.in_off _ (by simp)).symm.trans hz)

def shape (c : Arcs Ω Γ) (x : ℝ) := x*(c.L-x)/c.L^2

theorem shape_pos {x : ℝ} (hx : x ∈ Ioo 0 c.L) : 0 < shape c x :=
  div_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) (pow_pos c.pos _)

theorem kernel_in {x : ℝ} (hx : x ∈ Ioo 0 c.L) :
    arcKernel 0 c.L x = Real.exp (-(shape c x)⁻¹) := by
  simp only [arcKernel,sub_zero]
  exact ite_eq_right (shape_pos hx).not_ge

theorem kernel_analytic (c : Arcs Ω Γ) : AnalyticOnNhd ℝ (arcKernel 0 c.L) (Ioo 0 c.L) := by
  intro x hx
  have hs : AnalyticAt ℝ (shape c) x :=
    (analyticAt_id.fun_mul (analyticAt_const.sub analyticAt_id)).div_const
  apply ((hs.inv (shape_pos hx).ne').neg.rexp).congr
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (kernel_in hy).symm

theorem bump_analytic (c : Arcs Ω Γ) :
    AnalyticOnNhd ℝ (standardBump 0 c.L) (Ioo 0 c.L) :=
  fun x hx => (kernel_analytic c x hx).div_const

theorem bump_varies (h : p.u = standardBump 0 c.L) : NoPlateau p :=
  analytic_varies (by rw [h]; exact bump_analytic c)

theorem kernel_even (c : Arcs Ω Γ) (x : ℝ) :
    arcKernel 0 c.L (c.L-x) = arcKernel 0 c.L x := by
  unfold arcKernel
  congr 1
  ring

theorem bump_even (c : Arcs Ω Γ) (x : ℝ) :
    standardBump 0 c.L (c.L-x) = standardBump 0 c.L x := by
  rw [standardBump,standardBump,kernel_even]

def tilted (c : Arcs Ω Γ) (x : ℝ) := (1 + x/c.L) * arcKernel 0 c.L x

theorem tilted_pos {x : ℝ} (hx : x ∈ Ioo 0 c.L) : 0 < tilted c x := by
  rw [tilted,kernel_in hx]
  exact mul_pos (add_pos one_pos (div_pos hx.1 c.pos)) (Real.exp_pos _)

theorem tilted_off {x : ℝ} (hx : x ∉ Ioo 0 c.L) : tilted c x = 0 := by
  have h : shape c x ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    rcases le_or_gt x 0 with h|h
    · exact mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr (h.trans c.pos.le))
    exact mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr (le_of_not_gt fun h' => hx ⟨h,h'⟩))
  simp only [tilted,arcKernel,sub_zero,expNegInvGlue.zero_of_nonpos (show x*(c.L-x)/c.L^2 ≤ 0 from h),
    mul_zero]

theorem tilted_smooth (c : Arcs Ω Γ) : ContDiff ℝ ∞ (tilted c) :=
  (contDiff_const.add (contDiff_id.div_const _)).mul (expNegInvGlue.contDiff.comp
    (((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)).div_const _))

theorem tilted_mass (c : Arcs Ω Γ) : 0 < ∫ x, tilted c x := by
  have hc : HasCompactSupport (tilted c) :=
    HasCompactSupport.of_support_subset_isCompact (K := Icc 0 c.L) isCompact_Icc
      fun y hy => Ioo_subset_Icc_self (by_contra fun h => hy (tilted_off h))
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr c.pos
  apply (tilted_smooth c).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc _
    (tilted_pos hx).ne'
  intro y
  by_cases hy : y ∈ Ioo 0 c.L
  · exact (tilted_pos hy).le
  exact (tilted_off hy).ge

/-- Replace just the inlet by the normalized analytic example. -/
def exampleDensity (p : Densities c) : Densities c where
  u x := tilted c x / ∫ y, tilted c y
  v := p.v
  smooth_u := (tilted_smooth c).div_const _
  smooth_v := p.smooth_v
  in_pos _ hx := div_pos (tilted_pos hx) (tilted_mass c)
  in_off _ hx := by rw [tilted_off hx,zero_div]
  out_pos := p.out_pos
  out_off := p.out_off
  mass_u := by rw [integral_div,div_self (tilted_mass c).ne']
  mass_v := p.mass_v

theorem example_formula (p : Densities c) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ Ioo (0:ℝ) 1, (exampleDensity p).u (y*c.L) =
      C * (1+y) * Real.exp (-1/y-1/(1-y)) := by
  refine ⟨_,inv_pos.mpr (tilted_mass c),fun y hy => ?_⟩
  have hx : y*c.L ∈ Ioo 0 c.L :=
    ⟨mul_pos hy.1 c.pos,mul_lt_of_lt_one_left c.pos hy.2⟩
  have hs : -(shape c (y*c.L))⁻¹ = -1/y-1/(1-y) := by
    have he : shape c (y*c.L) = y*(1-y) := by
      unfold shape
      have hn := c.pos.ne'
      field_simp
    rw [he]
    have h₁ := hy.1.ne'
    have h₂ := (sub_pos.mpr hy.2).ne'
    field_simp
    ring
  change tilted c (y*c.L) / _ = _
  rw [tilted,kernel_in hx,hs,mul_div_cancel_right₀ _ c.pos.ne',div_eq_inv_mul,mul_assoc]

theorem example_analytic (p : Densities c) :
    AnalyticOnNhd ℝ (exampleDensity p).u (Ioo 0 c.L) := by
  intro x hx
  exact ((analyticAt_const.add analyticAt_id.div_const).fun_mul (kernel_analytic c x hx)).div_const

theorem example_asymmetric (p : Densities c) : Asymmetric (exampleDensity p) := by
  intro he
  let x := c.L / 3
  have hx : x ∈ Ioo 0 c.L := by unfold x; constructor <;> linarith [c.pos]
  have hp : arcKernel 0 c.L x ≠ 0 := by rw [kernel_in hx]; exact (Real.exp_pos _).ne'
  have h := he x
  simp only [exampleDensity,div_left_inj' (tilted_mass c).ne'] at h
  simp only [tilted,kernel_even,
    mul_left_inj' hp,add_right_inj,div_left_inj' c.pos.ne'] at h
  unfold x at h
  linarith [c.pos]

end SingleControl.HeightTopology
