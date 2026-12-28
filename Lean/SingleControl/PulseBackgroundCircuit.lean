module
public import SingleControl.PulseBackgroundExtension

/-! # Arclength data and uniform variation of the extended field -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral.ExtensionBounds
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.WallData (Formula Wall Extension)
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Wall dom}
  {e : Extension c} {K M : ℝ} {f : ℝ → ℝ → ℝ}

def lift (e : Extension c) (f : ℝ → ℝ → ℝ) (t : ℝ) := e.apply (f t)

theorem lift_support (e : Extension c) (f : ℝ → ℝ → ℝ) :
    tsupport (lift e f) ⊆ tsupport f := by
  refine closure_mono (fun t ht => ?_)
  change e.apply (f t) ≠ 0 at ht
  exact fun h => ht ((congrArg e.apply h).trans (zero e.formula))

theorem lift_trace (e : Extension c) (hp : ∀ t, Function.Periodic (f t) c.L) (t s : ℝ) :
    lift e f t (c.path s) = f t s := e.right _ (hp t) s

theorem lift_smooth_time (e : Extension c) (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (lift e f)) := time_smooth e.formula hf

def circuit (c : Wall dom) (hf : ContDiff ℝ ∞ (Function.uncurry f)) (t : ℝ) :
    C(Icc (0:ℝ) c.L,ℝ) :=
  ⟨fun s => f t s,hf.continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩

theorem change_le (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hp : ∀ t, Function.Periodic (f t) c.L) (y x s : ℝ) :
    ‖f y s - f x s‖ ≤ dist (circuit c hf y) (circuit c hf x) := by
  obtain ⟨r,hr,he⟩ := c.covers (c.mem s)
  obtain ⟨n,hn⟩ := c.congr he.symm
  rw [hn,(hp y).zsmul n r,(hp x).zsmul n r,dist_eq_norm]
  exact (circuit c hf y - circuit c hf x).norm_coe_le_norm ⟨r,Ico_subset_Icc_self hr⟩

theorem lift_increment (h : Estimate Ω e.apply K)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hp : ∀ t, Function.Periodic (f t) c.L)
    (x y : ℝ) (p : Plane) (hi : p ∈ closure Ω) :
    ‖lift e f y p - lift e f x p‖ ≤ K * dist (circuit c hf y) (circuit c hf x) := by
  have hv := h.sup dist_nonneg (f y-f x) (change_le hf hp y x) p hi
  rw [subtract e.formula] at hv
  exact hv

end SingleControl.ImpulseGeneral.ExtensionBounds
