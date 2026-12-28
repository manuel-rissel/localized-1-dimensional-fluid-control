module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.UnconditionalLifts
public import Boundary.GreenTangent
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Boundary extrema of the harmonic streams

The oriented tangential derivative of each stream is the negative
of the prescribed flux density. The zero total flux gives equal
values at the ends of the active arc. No additional values arise
on the rest of the wall, where the tangential derivative vanishes.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Spatial Switched Set MeasureTheory Filter
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}

omit spatialPair in
theorem Domain.wall_curve (dom : Domain Ω Γ) :
    ∃ γ : ℝ → Plane, Differentiable ℝ γ ∧ range γ = frontier Ω := by
  obtain ⟨d⟩ := dom.discMap
  obtain ⟨F,hF,_,hb,_⟩ :=
    DiscMap.regularBoundary dom (DiscMap.regularExtension dom (dom.disc_extension d))
  let e (t : ℝ) := Complex.exp (t * Complex.I)
  have he : Differentiable ℝ e := by unfold e; fun_prop
  refine ⟨(HalfPlane.plane ∘ F) ∘ e, (HalfPlane.plane.differentiable.comp
    (hF.differentiable (by simp))).comp he,?_⟩
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact hb.mapsTo (mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I t))
  · intro hx
    obtain ⟨z,hz,rfl⟩ := hb.surjOn hx
    have h : e z.arg = z := by
      simpa only [mem_sphere_zero_iff_norm.mp hz,Complex.ofReal_one,one_mul] using
        Complex.norm_mul_exp_arg_mul_I z
    exact ⟨z.arg,congrArg (HalfPlane.plane ∘ F) h⟩

omit spatialPair in
private theorem tangent_zero {x v : Plane} {ψ ρ : Plane → ℝ}
    (hn : gradient ρ x ≠ 0) (hv : fderiv ℝ ρ x v = 0)
    (hψ : fderiv ℝ ρ x (Extension.field ψ x) = 0) :
    fderiv ℝ ψ x v = 0 := by
  rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates] at hv hψ ⊢
  simp only [smul_eq_mul, Extension.field] at hv hψ ⊢
  by_contra h
  apply hn
  ext i
  fin_cases i
  · simp only [Fin.zero_eta,gradient_zero,PiLp.zero_apply]
    apply mul_right_cancel₀ h
    linear_combination fderiv ℝ ψ x (1,0) * hv - v.2 * hψ
  · simp only [Fin.reduceFinMk,gradient_one,PiLp.zero_apply]
    apply mul_right_cancel₀ h
    linear_combination fderiv ℝ ψ x (0,1) * hv + v.1 * hψ

variable {s : Stream} {P : ℝ → ℝ × ℝ}

omit spatialPair in
private theorem wall_value (dom : Domain Ω Γ) (hs : s.Realizes c P)
    (hp : ∀ t ∉ Icc (1:ℝ) 4, P t = 0) {x : Plane} (hx : x ∈ frontier Ω) :
    ∃ t ∈ Icc (1:ℝ) 4, s.ψ (c.ξ t) = s.ψ x := by
  obtain ⟨γ,hγ,hwall⟩ := dom.wall_curve
  have hw (t : ℝ) : γ t ∈ frontier Ω := hwall ▸ mem_range_self t
  let U := γ ⁻¹' (c.ξ '' Icc (1:ℝ) 4)ᶜ
  have hu : IsOpen U := c.compact_subarc.isClosed.isOpen_compl.preimage hγ.continuous
  let f := s.ψ ∘ γ
  have hf : Differentiable ℝ f := (s.smooth.differentiable (by simp)).comp hγ
  have hd : EqOn (deriv f) 0 U := by
    intro t ht
    obtain ⟨ρ,hρ,hn,hz,hv⟩ := Green.defining_tangent hs hp (hw t) ht dom
    have he : ρ ∘ γ =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [(hγ t).continuousAt.eventually hz.eventually_nhds] with r hr
      exact Chart.defining_zero hρ.continuous (hw r) hr
    have h := (hγ t).hasDerivAt
    have h₀ := ((hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h).unique
      ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq he)
    exact ((s.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h).deriv.trans
      (tangent_zero hn h₀ hv)
  by_contra h
  let A := f ⁻¹' {s.ψ x}
  have ha : A ⊆ U := by
    intro t ht
    rintro ⟨y,hy,he⟩
    exact h ⟨y,hy,(congrArg s.ψ he).trans ht⟩
  have hop : IsOpen A := (inter_eq_self_of_subset_right ha) ▸
    hu.isOpen_inter_preimage_of_deriv_eq_zero hf.differentiableOn hd {s.ψ x}
  have hcl : IsClopen A := ⟨isClosed_singleton.preimage hf.continuous,hop⟩
  obtain ⟨a,ha⟩ : x ∈ range γ := hwall.symm ▸ hx
  have he := hcl.eq_univ ⟨a,congrArg s.ψ ha⟩
  have h₁ : c.ξ 1 ∈ frontier Ω := c.wall (c.image (by constructor <;> norm_num))
  obtain ⟨t,ht⟩ : c.ξ 1 ∈ range γ := hwall.symm ▸ h₁
  exact h ⟨1,by constructor <;> norm_num,(congrArg s.ψ ht.symm).trans
    (show t ∈ A by rw [he]; trivial)⟩

omit spatialPair in
private theorem stream_deriv (hs : s.Realizes c P)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (t : ℝ) (ht' : t ∈ Ioo (0:ℝ) 5) :
    HasDerivAt (s.ψ ∘ c.ξ) (-(P t).1) t := by
  have hd := ((c.smooth.contDiffAt (isOpen_Ioo.mem_nhds ht')).differentiableAt
    (by simp)).hasDerivAt
  refine ((s.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
  have h₀ := congrArg (fun v : Vec => v 0) (ht t ht')
  have h₁ := congrArg (fun v : Vec => v 1) (ht t ht')
  simp [vector] at h₀ h₁
  rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates,h₀,h₁]
  simp only [smul_eq_mul]
  have hh := (eq_div_iff (c.rate_pos t).ne').mp (hs.flux t ht')
  simp [Transit.dot,Extension.field] at hh
  linarith

omit spatialPair in
private theorem profile_extrema (dom : Domain Ω Γ)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (hs : s.Realizes c P) (hp : ContDiff ℝ ∞ P) (hsub : tsupport P ⊆ Icc (1:ℝ) 4)
    (hflux : (∫ t, (P t).1) = 0) (hi : ∀ t ∈ Ioo (1:ℝ) 2, (P t).1 < 0)
    (ho : ∀ t ∈ Ioo (2:ℝ) 4, 0 ≤ (P t).1) :
    s.ψ (c.ξ 1) < s.ψ (c.ξ 2) ∧ ∀ x ∈ frontier Ω,
      s.ψ (c.ξ 1) ≤ s.ψ x ∧ s.ψ x ≤ s.ψ (c.ξ 2) := by
  let f := s.ψ ∘ c.ξ
  have h₀ : ∀ t ∉ Icc (1:ℝ) 4, P t = 0 := fun t ht' =>
    Function.notMem_support.mp fun h => ht' (hsub (subset_tsupport P h))
  have hd (t : ℝ) (hy : t ∈ Icc (1:ℝ) 4) : HasDerivAt f (-(P t).1) t :=
    stream_deriv hs ht t (Icc_subset_Ioo (by norm_num) (by norm_num) hy)
  have hc : ContinuousOn f (Icc (1:ℝ) 4) := fun t hy => (hd t hy).continuousAt.continuousWithinAt
  have he : f 4 = f 1 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (1:ℝ) ≤ 4)
      hc (fun t hy => hd t (Ioo_subset_Icc_self hy)) (hp.continuous.fst.neg.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 4),← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht' => by simp [h₀ t ht']),
      integral_neg,hflux,neg_zero] at h
    exact sub_eq_zero.mp h.symm
  have h₁ : Icc (1:ℝ) 2 ⊆ Icc 1 4 := Icc_subset_Icc le_rfl (by norm_num)
  have h₂ : Icc (2:ℝ) 4 ⊆ Icc 1 4 := Icc_subset_Icc (by norm_num) le_rfl
  have ha : StrictMonoOn f (Icc (1:ℝ) 2) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono h₁) ?_
    rw [interior_Icc]
    intro t hy
    rw [(hd t (h₁ (Ioo_subset_Icc_self hy))).deriv]
    exact neg_pos.mpr (hi t hy)
  have hb : AntitoneOn f (Icc (2:ℝ) 4) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hc.mono h₂)
      (fun t hy => (hd t (h₂ (interior_subset hy))).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    intro t hy
    rw [(hd t (h₂ (Ioo_subset_Icc_self hy))).deriv]
    exact neg_nonpos.mpr (ho t hy)
  have h12 : (1:ℝ) < 2 := by norm_num
  have h24 : (2:ℝ) ≤ 4 := by norm_num
  have hm := left_mem_Icc.mpr h12.le
  have hn := right_mem_Icc.mpr h12.le
  refine ⟨ha hm hn h12,?_⟩
  intro x hx
  obtain ⟨t,hy,hx'⟩ := wall_value dom hs h₀ hx
  rw [← hx']
  change f 1 ≤ f t ∧ f t ≤ f 2
  rcases le_total t 2 with h|h
  · have hm' : t ∈ Icc (1:ℝ) 2 := ⟨hy.1,h⟩
    exact ⟨ha.monotoneOn hm hm' hy.1,ha.monotoneOn hm' hn h⟩
  have hm' : t ∈ Icc (2:ℝ) 4 := ⟨h,hy.2⟩
  rw [← he]
  exact ⟨hb hm' (right_mem_Icc.mpr h24) hy.2,hb (left_mem_Icc.mpr h24) hm' h⟩

theorem HarmonicLifts.extrema (w : HarmonicLifts c)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (_hp : c.WallPair) (_hc : c.Embedded) :
    ∀ s ∈ ({w.first,w.first.second w.mean.meanStream} : Set Switched.Stream),
      s.ψ (c.ξ 1) < s.ψ (c.ξ 2) ∧ ∀ x ∈ frontier Ω,
        s.ψ (c.ξ 1) ≤ s.ψ x ∧ s.ψ x ≤ s.ψ (c.ξ 2) := by
  have hg (t : ℝ) (hy : t ∈ Ioo (1:ℝ) 2) : GatePair.g t = 0 :=
    GatePair.g_off t (fun h => by linarith [hy.2,h.1])
  have hf (t : ℝ) (hy : t ∈ Ioo (2:ℝ) 4) : GatePair.f t = 0 :=
    GatePair.f_off t (fun h => by linarith [hy.1,h.2])
  intro s hs
  rcases mem_insert_iff.mp hs with rfl|hs
  · refine profile_extrema w.mean.dom ht w.first_trace GatePair.P₁_smooth
      GatePair.P₁_localized GatePair.P₁_flux ?_ ?_
    · intro t hy
      exact sub_neg.mpr (by rw [hg t hy]; exact GatePair.f_pos t hy)
    · intro t hy
      exact sub_nonneg.mpr (by rw [hf t hy]; exact GatePair.g_nonneg t)
  rw [mem_singleton_iff.mp hs]
  refine profile_extrema w.mean.dom ht w.second_trace GatePair.P₂_smooth
    GatePair.P₂_localized GatePair.P₂_flux ?_ ?_
  · intro t hy
    rw [(GatePair.inlet_flux t hy).2.1]
    exact neg_neg_of_pos (mul_pos (lt_trans zero_lt_one (GatePair.ratio_mem t hy).1)
      (GatePair.f_pos _ hy))
  · intro t hy
    by_cases ho : t ∈ Ioo (3:ℝ) 4
    · exact (GatePair.outlet_flux t ho).2.1.le
    rw [GatePair.P₂_off t (by intro h; linarith [h.2,hy.1]) ho]
    exact le_rfl

end LocalizedBoundary
