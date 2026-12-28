module
public import SingleControl.Angular
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Half-turns on level curves -/
@[expose] public noncomputable section
namespace SingleControl.Hamilton.Box
open Real LocalizedBoundary LocalizedBoundary.Spatial Set Filter MeasureTheory
open scoped ContDiff Topology

variable {Ω : Set Plane} {ψ : Plane → ℝ} (B : Box) {F : ℝ → ℝ} {e : ℝ}

def radius (F : ℝ → ℝ) (e t : ℝ) := √(e / F t)

theorem radius_sq (hF : ∀ t, 0 < F t) (he : 0 < e) (t : ℝ) :
    (radius F e t)^2 = e / F t := Real.sq_sqrt (div_pos he (hF t)).le

theorem radial (hψ : ContDiff ℝ ∞ ψ) {t d c : ℝ}
    (h : ∀ᶠ r in 𝓝 d, ψ (B.point t r) = r^2 * c) :
    fderiv ℝ ψ (B.point t d) (B.point t d - B.o) = 2*d^2*c := by
  have hp : HasDerivAt (B.point t) (B.ray t) d := by
    simpa only [one_smul] using! ((hasDerivAt_id' d).smul_const (B.ray t)).const_add B.o
  have hx := (hψ.differentiable (by simp) (B.point t d)).hasFDerivAt.comp_hasDerivAt d hp
  have hy := ((hasDerivAt_id' d).pow 2).mul_const c
  have hz := hx.unique (hy.congr_of_eventuallyEq h)
  rw [show B.point t d - B.o = d • B.ray t by simp [point],map_smul,smul_eq_mul,hz]
  norm_num
  ring

def rate (F : ℝ → ℝ) (t : ℝ) := B.a * B.b / (2 * F t)
def halfTime (F : ℝ → ℝ) := ∫ t in (0:ℝ)..π, B.rate F t

theorem trajectory (g : Extension.Flow (closure Ω) ψ) (hψ : ContDiff ℝ ∞ ψ)
    (hF : ∀ t, 0 < F t) (hf : Differentiable ℝ F) (he : 0 < e)
    (hin : ∀ t, B.point t (radius F e t) ∈ closure Ω)
    (h : ∀ t, ∀ᶠ r in 𝓝 (radius F e t), ψ (B.point t r) = r^2 * F t)
    (t : ℝ) :
    HasDerivAt (fun s => B.point s (radius F e s))
      (B.rate F t • g.Z (B.point t (radius F e t))) t := by
  have hp : 0 < e / F t := div_pos he (hF t)
  have hd : DifferentiableAt ℝ (radius F e) t :=
    ((differentiableAt_const e).div (hf t) (hF t).ne').sqrt hp.ne'
  obtain ⟨y,hy,hw⟩ := B.angular hd
  rw [g.agree _ (hin t)]
  have hz : (ψ ∘ (fun s => B.point s (radius F e s))) = fun _ => e := by
    ext s
    rw [Function.comp_apply,(h s).self_of_nhds,radius_sq hF he,div_mul_cancel₀ _ (hF s).ne']
  have ht := (hψ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hy
  rw [hz] at ht
  have h₀ := ht.unique (hasDerivAt_const _ _)
  have heq : y = B.rate F t • Extension.field ψ (B.point t (radius F e t)) := by
    apply speed (x := B.point t (radius F e t) - B.o) _ h₀
    · rw [hw,B.radial hψ (h t),rate]
      have hft := hF t
      field_simp
    · rw [B.radial hψ (h t),radius_sq hF he]
      have hft := hF t
      positivity
  rw [← heq]
  exact hy

theorem half_turn (g : Extension.Flow (closure Ω) ψ) (hψ : ContDiff ℝ ∞ ψ)
    (hF : ∀ t, 0 < F t) (hf : Differentiable ℝ F) (hp : Function.Periodic F π)
    (he : 0 < e) (hin : ∀ t, B.point t (radius F e t) ∈ closure Ω)
    (h : ∀ t, ∀ᶠ r in 𝓝 (radius F e t), ψ (B.point t r) = r^2 * F t)
    (t : ℝ) :
    g.Φ (B.halfTime F) (B.point t (radius F e t)) =
      B.o + B.o - B.point t (radius F e t) := by
  have hc : Continuous (B.rate F) := continuous_const.div
    (continuous_const.mul hf.continuous) (fun x => (mul_pos (by norm_num) (hF x)).ne')
  have hper : Function.Periodic (B.rate F) π := fun t => by simp [rate,hp t]
  let T (x : ℝ) := ∫ s in t..x, B.rate F s
  have ht (x) : HasDerivAt T (B.rate F x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable t x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have eq := follow g ht (B.trajectory g hψ hF hf he hin h) t (t+π)
  have heq : T (t+π) - T t = B.halfTime F := by
    simpa [T,halfTime] using hper.intervalIntegral_add_eq t 0
  rw [heq] at eq
  rw [eq]
  ext <;> simp [point,ray,radius,hp t] <;> ring

end SingleControl.Hamilton.Box
