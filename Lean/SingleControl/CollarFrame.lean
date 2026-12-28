module

public import SingleControl.CollarAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Rotated gradients in the oriented parallel frame
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open Real

variable {L R δ h d : ℝ} {Ω E : Set Plane} {f : Frame L} {ψ : Plane → ℝ}

theorem eval_basis (A : Plane →L[ℝ] ℝ) (v : Plane) :
    A v = v.1 * A (1,0) + v.2 * A (0,1) := by
  calc A v = A (v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane)) := by simp
       _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem rotate_frame (A : Plane →L[ℝ] ℝ) (f : Frame L) (s : ℝ) :
    (-(A (0,1)),A (1,0)) =
    (-A (-f.n s)) • f.T s + (A (f.T s)) • (-f.n s) := by
  rw [eval_basis A (-f.n s),eval_basis A (f.T s)]
  ext <;> simp [Frame.T,rotate]
  · linear_combination A (0,1) * f.unit s
  · linear_combination -A (1,0) * f.unit s

theorem velocity_chart (f : Frame L) (hψ : ContDiff ℝ ∞ ψ) (s : ℝ) (hj : 0 < f.J s d) :
    Extension.field ψ (f.chart s d) =
    (-deriv (fun u => ψ (f.chart s u)) d / f.J s d) • (f.J s d • f.T s) +
    (deriv (fun u => ψ (f.chart u d)) s / f.J s d) • (-f.n s) := by
  rw [dd_pull f hψ,ds_pull f hψ,map_smul,smul_eq_mul,smul_smul,div_mul_cancel₀ _ hj.ne',
    mul_div_cancel_left₀ _ hj.ne']
  exact rotate_frame _ f s

namespace Profile
variable (p : Profile L R)

theorem velocity_formula (b : Band f Ω E δ R) (hh : 0 < h) (s : ℝ) (hd : d ∈ Ioo 0 δ) :
    Extension.field (p.physical f h) (f.chart s d) =
      (-p.Fd h s d / f.J s d) • (f.J s d • f.T s) + (p.Fs h s d / f.J s d) • (-f.n s) := by
  have he (s : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 δ) :
      p.physical f h (f.chart s t) = p.F h (s,t) :=
    b.realize_inside (p.repeats h)
      (fun a e he => p.off h a e ((half_lt_self b.positive).le.trans he)) s ht
  have hz : (fun u => p.physical f h (f.chart s u)) =ᶠ[𝓝 d] (fun t => p.F h (s,t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hd] with t ht
    exact he s ht
  have hj := b.tube.regular s d ⟨hd.1.le,by linarith [hd.1,hd.2]⟩
  rw [velocity_chart f (p.smooth_physical b h) s hj,hz.deriv_eq,
    funext (fun t => he t hd),p.ds hh,p.dd hh]

theorem velocity_core (b : Band f Ω E δ R) (h : ℝ) {x : Plane} (hx : x ∈ E) :
    Extension.field (p.physical f h) x = 0 := by
  simp [physical,Extension.field,(b.core_zero (p.off h) hx).fderiv_eq]

end Profile
end SingleControl.CollarWave
