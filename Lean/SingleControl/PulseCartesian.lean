module

public import SingleControl.PulsePhysical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Cartesian maximum principle for passive packets

The same argument applies to the whole fluid region and to the compact
region behind the boundary collar. The drift need not be bounded in this
estimate since it vanishes against the gradient at an interior extremum.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

abbrev Flow := ℝ → Plane → ℝ

def Hess (f : Plane → ℝ) (x : Plane) := fderiv ℝ (fderiv ℝ f) x
def laplace (f : Plane → ℝ) (x : Plane) : ℝ :=
  Hess f x (1,0) (1,0) + Hess f x (0,1) (0,1)

/-- Classical passive advection and diffusion in the plane, from rest. -/
structure ClassicalFlow (A : Set Plane) (Y : Plane → Plane) (b : ℝ → ℝ) (e ρ : ℝ)
    (u : Flow) : Prop where
  cont : ContinuousOn (Function.uncurry u) (Icc (e-ρ^2) e ×ˢ A)
  init : ∀ x ∈ A, u (e-ρ^2) x = 0
  first : ∀ t ∈ Ioo (e-ρ^2) e, ∀ x ∈ interior A, DifferentiableAt ℝ (u t) x
  second : ∀ t ∈ Ioo (e-ρ^2) e, ∀ x ∈ interior A, DifferentiableAt ℝ (fderiv ℝ (u t)) x
  pde : ∀ t ∈ Ioo (e-ρ^2) e, ∀ x ∈ interior A, HasDerivAt (fun v => u v x)
    (laplace (u t) x - b (phase e ρ t) / ρ * fderiv ℝ (u t) x (Y x)) t

variable {A E : Set Plane} {Y : Plane → Plane} {b : ℝ → ℝ} {e ρ t M : ℝ}
  {u : Flow} {x : Plane}

lemma hessian_nonpos {f : Plane → ℝ} (h : IsLocalMax f x)
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hdd : DifferentiableAt ℝ (fderiv ℝ f) x)
    (v : Plane) : Hess f x v v ≤ 0 := by
  let p := fun s : ℝ => x + s • v
  have h₀ : p 0 = x := by simp [p]
  have hp (s : ℝ) : HasDerivAt p v s := by
    simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const v).const_add x
  let g := fun s => fderiv ℝ f (p s) v
  have hg : HasDerivAt g (Hess f x v v) 0 := by
    have hd' : DifferentiableAt ℝ (fderiv ℝ f) (p 0) := by rw [h₀]; exact hdd
    have hw := (hd'.hasFDerivAt.comp_hasDerivAt 0 (hp 0)).clm_apply (hasDerivAt_const (0:ℝ) v)
    simpa only [h₀,map_zero,add_zero,Hess] using! hw
  have hp₀ : Tendsto p (𝓝 0) (𝓝 x) := by
    simpa only [h₀] using (hp 0).continuousAt.tendsto
  have he : g 0 = 0 := by
    simp only [g,h₀,h.hasFDerivAt_eq_zero hd.self_of_nhds.hasFDerivAt,
      zero_apply]
  by_contra! hpos
  have h₁ := (hasDerivAt_iff_tendsto_slope_left_right.mp hg).2.eventually (lt_mem_nhds hpos)
  have h₂ := (hp₀.eventually hd).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  have h₃ := (hp₀.eventually h).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ((h₁.and h₂).and h₃)
  have hu : 0 < r := hr
  have hr₀ := (hr' (right_mem_Ioc.mpr hu)).2
  have hf (s : ℝ) (hs : s ∈ Icc (0:ℝ) r) : HasDerivAt (f ∘ p) (g s) s := by
    have hh : DifferentiableAt ℝ f (p s) := by
      rcases hs.1.eq_or_lt with h0 | h0
      · rw [← h0,h₀]
        exact hd.self_of_nhds
      · exact (hr' ⟨h0,hs.2⟩).1.2
    exact hh.hasFDerivAt.comp_hasDerivAt s (hp s)
  obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope (f ∘ p) g hu
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs => hf s (Ioo_subset_Icc_self hs))
  have hs : 0 < slope g 0 y := (hr' (Ioo_subset_Ioc_self hy)).1.1
  rw [slope_def_field,he,sub_zero,hy',Function.comp_apply,Function.comp_apply,h₀] at hs
  exact hs.not_ge (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr₀) (sub_nonneg.mpr hu.le))
    (sub_nonneg.mpr hy.1.le))

namespace ClassicalFlow
variable (p : ClassicalFlow A Y b e ρ u)
include p

lemma restrict (hE : E ⊆ A) : ClassicalFlow E Y b e ρ u where
  cont := p.cont.mono (fun _ h => ⟨h.1,hE h.2⟩)
  init x hx := p.init x (hE hx)
  first t ht x hx := p.first t ht x (interior_mono hE hx)
  second t ht x hx := p.second t ht x (interior_mono hE hx)
  pde t ht x hx := p.pde t ht x (interior_mono hE hx)

omit p in
private lemma fd_neg (f : Plane → ℝ) : fderiv ℝ (-f) = -fderiv ℝ f := by
  funext x
  exact fderiv_neg

lemma neg : ClassicalFlow A Y b e ρ (-u) where
  cont := p.cont.neg
  init x hx := by simp [p.init x hx]
  first t ht x hx := (p.first t ht x hx).neg
  second t ht x hx := by
    simp only [Pi.neg_apply,fd_neg]
    exact (p.second t ht x hx).neg
  pde t ht x hx := by
    refine (p.pde t ht x hx).neg.congr_deriv ?_
    simp only [Pi.neg_apply,laplace,Hess,fd_neg,fderiv_neg,neg_apply]
    ring

private lemma derivative_sign {t : ℝ} (ht : t ∈ Ioo (e-ρ^2) e)
    (hx : x ∈ interior A) (hm : IsLocalMax (u t) x) :
    ∃ d, HasDerivAt (fun s => u s x) d t ∧ d ≤ 0 := by
  have h₀ := hm.hasFDerivAt_eq_zero (p.first _ ht _ hx).hasFDerivAt
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (u t) y := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy using p.first _ ht y hy
  refine ⟨_,p.pde _ ht _ hx,?_⟩
  rw [h₀,zero_apply,mul_zero,sub_zero,laplace]
  exact add_nonpos (hessian_nonpos hm hd (p.second _ ht _ hx) _)
    (hessian_nonpos hm hd (p.second _ ht _ hx) _)

theorem upper (hA : IsCompact A) (hM : 0 ≤ M)
    (hw : ∀ q ∈ Icc (e-ρ^2) e, ∀ y ∈ frontier A, u q y ≤ M)
    (ht : t ∈ Icc (e-ρ^2) e) (hx : x ∈ A) : u t x ≤ M := by
  let l := e-ρ^2
  have hint : ∀ q ∈ Ioo l e, u q x ≤ M := by
    intro q hq
    by_contra! hpos
    let ε := (u q x-M)/(q-l+1)
    have hε : 0 < ε := div_pos (sub_pos.mpr hpos) (by linarith [hq.1])
    have hε' : ε*(q-l+1) = u q x-M :=
      div_mul_cancel₀ _ (by linarith [hq.1] : q-l+1 ≠ 0)
    let f := fun w : ℝ × Plane => u w.1 w.2 - ε*(w.1-l)
    have hf : ContinuousOn f (Icc l q ×ˢ A) :=
      (p.cont.mono fun _ h => ⟨⟨h.1.1,h.1.2.trans hq.2.le⟩,h.2⟩).sub
        (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn
    have hm : (q,x) ∈ Icc l q ×ˢ A := ⟨⟨hq.1.le,le_rfl⟩,hx⟩
    obtain ⟨⟨s,y⟩,⟨hs,hy⟩,hmax⟩ := (isCompact_Icc.prod hA).exists_isMaxOn ⟨_,hm⟩ hf
    change s ∈ Icc l q at hs
    change y ∈ A at hy
    have hh : M < u s y := by
      have hc : u q x - ε*(q-l) ≤ u s y - ε*(s-l) := hmax hm
      linarith [mul_nonneg hε.le (sub_nonneg.mpr hs.1)]
    have hs' : s ∈ Ioo l e :=
      ⟨lt_of_le_of_ne hs.1 (fun he => by rw [← he,p.init y hy] at hh; linarith),hs.2.trans_lt hq.2⟩
    have hy' : y ∈ interior A := by
      by_contra he
      exact hh.not_ge (hw s (Ioo_subset_Icc_self hs') y (by rw [hA.isClosed.frontier_eq];exact ⟨hy,he⟩))
    have hm' : IsMaxOn (u s) A y := by
      intro z hz
      exact (sub_le_sub_iff_right (ε*(s-l))).mp (hmax (a := (s,z)) ⟨hs,hz⟩)
    obtain ⟨d,hd,hn⟩ := p.derivative_sign hs' hy' (hm'.isLocalMax (mem_interior_iff_mem_nhds.mp hy'))
    have htime := (hasDerivAt_iff_tendsto_slope_left_right.mp
      (hd.fun_sub (((hasDerivAt_id' s).sub_const l).const_mul ε))).1
    have h₀ : 0 ≤ d - ε * 1 := by
      apply ge_of_tendsto htime
      filter_upwards [Icc_mem_nhdsLT hs'.1] with v hv
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax (a := (v,y))
        ⟨⟨hv.1,hv.2.trans hs.2⟩,hy⟩)) (sub_nonpos.mpr hv.2)
    linarith
  rcases ht.1.eq_or_lt with he|he
  · rw [← he,p.init x hx]
    exact hM
  have hc : ContinuousOn (fun q => u q x) (Icc l e) :=
    p.cont.comp (continuous_id.prodMk (continuous_const (y := x))).continuousOn
      (fun _ hq => ⟨hq,hx⟩)
  have hu : Tendsto (fun q => u q x) (𝓝[<] t) (𝓝 (u t x)) := by
    refine (hc t ht).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
    filter_upwards [Icc_mem_nhdsLT he] with q hq using ⟨hq.1,hq.2.trans ht.2⟩
  apply le_of_tendsto hu
  filter_upwards [Ioo_mem_nhdsLT he] with q hq using hint q ⟨hq.1,hq.2.trans_le ht.2⟩

theorem bound (hA : IsCompact A) (hM : 0 ≤ M)
    (hw : ∀ q ∈ Icc (e-ρ^2) e, ∀ y ∈ frontier A, |u q y| ≤ M)
    (ht : t ∈ Icc (e-ρ^2) e) (hx : x ∈ A) : |u t x| ≤ M :=
  abs_le.mpr ⟨neg_le.mp (p.neg.upper hA hM (fun q hq y hy =>
    (neg_le_abs _).trans (hw q hq y hy)) ht hx),
    p.upper hA hM (fun q hq y hy => (le_abs_self _).trans (hw q hq y hy)) ht hx⟩

end ClassicalFlow
end SingleControl.Pulse.Cartesian
