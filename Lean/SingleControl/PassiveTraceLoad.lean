module
public import SingleControl.PassiveTraceTime

/-! The reduced forcing for arbitrary independent normal and scalar signals. -/

@[expose] public noncomputable section
namespace SingleControl.PassiveTrace
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Passive
open SingleControl.AppendixWall (smooth_slice smooth_time smooth_space)
open Planar.WallData (read read_ae)
open scoped ContDiff Topology InnerProductSpace
variable {Ω Γ : Set Plane} {Y : Plane → Plane} {M : Scalar Ω →L[ℝ] H Ω}
  {V₀ : H Ω} {s : Slot} {u g : Flow} {α : ℝ → ℝ} {T t : ℝ}

theorem space {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Plane → E} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => fderiv ℝ (f z.1) z.2) := by
  let e := ContinuousLinearMap.inr ℝ ℝ Plane
  have hc : ContDiff ℝ ∞ (fun z : ℝ × Plane => (fderiv ℝ (Function.uncurry f) z).comp e) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
  convert hc using 1
  funext ⟨t,x⟩
  have he : HasFDerivAt (fun y : Plane => (t,y)) e x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id _)
  exact ((hf.differentiable (by simp) (t,x)).hasFDerivAt.comp x he).fderiv

theorem lap (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => laplace (g z.1) z.2) := by
  have hh := space (f := fun t => fderiv ℝ (g t)) (space hg)
  exact ((hh.clm_apply contDiff_const).clm_apply contDiff_const).add
    ((hh.clm_apply contDiff_const).clm_apply contDiff_const)

def load (Y : Plane → Plane) (α : ℝ → ℝ) (g : Flow) (t : ℝ) (x : Plane) :=
  dt g t x - laplace (g t) x + α t * fderiv ℝ (g t) x (Y x)

theorem load_smooth (hy : ContDiff ℝ ∞ Y) (ha : ContDiff ℝ ∞ α)
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    ContDiff ℝ ∞ (Function.uncurry (load Y α g)) :=
  ((dt_smooth hg).sub (lap hg)).add ((ha.comp contDiff_fst).mul
    ((space hg).clm_apply (hy.comp contDiff_snd)))

theorem load_off (Y : Plane → Plane) (α : ℝ → ℝ)
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (h₀ : g =ᶠ[𝓝 0] 0) :
    load Y α g =ᶠ[𝓝 0] 0 := by
  filter_upwards [eventually_eventually_nhds.mpr h₀] with t ht
  funext x
  have he : (fun r => g r x) =ᶠ[𝓝 t] (fun _ => (0:ℝ)) :=
    ht.mono fun _ h => congrFun h x
  have hd : dt g t x = 0 := by
    rw [show dt g t x = _ from (smooth_time hg t x).deriv.symm,he.deriv_eq,deriv_const]
  have hz : g t = 0 := (show g =ᶠ[𝓝 t] 0 from ht).eq_of_nhds
  simp [load,hd,hz,laplace,Hess]

theorem load_flat (dom : Domain Ω Γ) (T : ℝ) (hy : ContDiff ℝ ∞ Y) (ha : ContDiff ℝ ∞ α)
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (h₀ : g =ᶠ[𝓝 0] 0) :
    ∀ n, Flat T n (sample dom (load_smooth hy ha hg)) := by
  apply Flat.of_smooth T (sample_smooth dom _)
  filter_upwards [load_off Y α hg h₀] with t ht using sample_zero dom _ ht

end SingleControl.PassiveTrace
