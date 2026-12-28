module
public import Boundary.SeeleyData
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Divergence on a half-plane

Integrate the first derivative on each horizontal half-line and the
second on each vertical line. Only the value at the end of a horizontal
half-line remains, giving the outward flux at the wall.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.Green
open Spatial Set MeasureTheory Filter
open scoped Topology ContDiff

def div (X : Plane → Plane) (x : Plane) : ℝ :=
  (fderiv ℝ X x (1,0)).1 + (fderiv ℝ X x (0,1)).2

variable {X : Plane → Plane}

/-- A coordinate line eventually leaves the support in both directions. -/
private theorem vanish (hk : HasCompactSupport X) {p : Plane → ℝ} (hp : Continuous p)
    (u : ℝ → Plane) (hu : ∀ t, p (u t) = t) :
    Tendsto (X ∘ u) (cocompact ℝ) (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [(hk.isCompact.image hp).compl_mem_cocompact] with t ht
  symm
  apply Function.notMem_support.mp
  exact fun hn => ht ⟨u t, subset_tsupport X hn, hu t⟩

/-- Fubini reduces the flux through a vertical strip to a one-dimensional
fundamental theorem. The integral of the vertical derivative vanishes. -/
private theorem strip_div (hs : ContDiff ℝ ∞ X) (hk : HasCompactSupport X)
    (s : Set ℝ) (L : ℝ → ℝ)
    (h : ∀ f g : ℝ → ℝ, (∀ t, HasDerivAt f (g t) t) → Integrable g →
      Tendsto f (cocompact ℝ) (𝓝 0) → (∫ t in s, g t) = L (f 0)) :
    (∫ z in s ×ˢ (univ : Set ℝ), div X z) = ∫ y : ℝ, L (X (0,y)).1 := by
  let a (z : Plane) := (fderiv ℝ X z (1,0)).1
  let b (z : Plane) := (fderiv ℝ X z (0,1)).2
  have hc := (hs.fderiv_right (m := ∞) (by simp)).continuous
  have ha : Integrable a ((volume : Measure ℝ).prod volume) :=
    (hc.clm_apply (continuous_const (y := ((1,0) : Plane)))).fst.integrable_of_hasCompactSupport
      ((hk.fderiv_apply ℝ (1,0)).comp_left (g := Prod.fst) rfl)
  have hb : Integrable b ((volume : Measure ℝ).prod volume) :=
    (hc.clm_apply (continuous_const (y := ((0,1) : Plane)))).snd.integrable_of_hasCompactSupport
      ((hk.fderiv_apply ℝ (0,1)).comp_left (g := Prod.snd) rfl)
  have ha' := ha.integrableOn (s := s ×ˢ univ)
  have hb' := hb.integrableOn (s := s ×ˢ univ)
  unfold IntegrableOn at ha' hb'
  rw [← Measure.restrict_prod_eq_prod_univ] at ha' hb'
  change (∫ z in s ×ˢ (univ : Set ℝ), a z + b z ∂volume.prod volume) = _
  rw [← Measure.restrict_prod_eq_prod_univ, integral_add ha' hb',
    integral_prod_symm _ ha', integral_prod _ hb']
  have hv : (∫ x in s, ∫ y : ℝ, b (x,y)) = 0 := by
    rw [← integral_zero ℝ ℝ (μ := volume.restrict s)]
    apply integral_congr_ae
    filter_upwards [hb'.prod_right_ae] with x hx
    have hd (t : ℝ) : HasDerivAt (fun y => (X (x,y)).2) (b (x,t)) t :=
      (hs.differentiable (by simp) (x,t)).hasFDerivAt.snd.comp_hasDerivAt t
        ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
    have hv := (vanish hk continuous_snd (fun t => (x,t)) (fun _ => rfl)).snd_nhds
    exact (integral_of_hasDerivAt_of_tendsto hd hx (hv.mono_left atBot_le_cocompact)
      (hv.mono_left atTop_le_cocompact)).trans (sub_self _)
  rw [hv, add_zero]
  apply integral_congr_ae
  filter_upwards [ha.prod_left_ae] with y hy
  refine h (fun t => (X (t,y)).1) (fun t => a (t,y)) (fun t => ?_) hy ?_
  · exact (hs.differentiable (by simp) (t,y)).hasFDerivAt.fst.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
  · exact (vanish hk continuous_fst (fun t => (t,y)) (fun _ => rfl)).fst_nhds

theorem half_div (hs : ContDiff ℝ ∞ X) (hk : HasCompactSupport X) :
    (∫ x in {x : Plane | x.1 < 0}, div X x) = ∫ y : ℝ, (X (0,y)).1 := by
  rw [show {x : Plane | x.1 < 0} = Iio (0 : ℝ) ×ˢ univ by ext; simp]
  refine strip_div hs hk _ id ?_
  intro f g hd hg hv
  rw [← integral_Iic_eq_integral_Iio,
    integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hg.integrableOn
      (hv.mono_left atBot_le_cocompact), sub_zero]
  rfl

theorem full_div (hs : ContDiff ℝ ∞ X) (hk : HasCompactSupport X) :
    (∫ x, div X x) = 0 := by
  have h := strip_div hs hk univ (fun _ => 0) (by
    intro f g hd hg hv
    rw [setIntegral_univ, integral_of_hasDerivAt_of_tendsto hd hg
      (hv.mono_left atBot_le_cocompact) (hv.mono_left atTop_le_cocompact), sub_zero])
  simpa using h

end LocalizedBoundary.Green
