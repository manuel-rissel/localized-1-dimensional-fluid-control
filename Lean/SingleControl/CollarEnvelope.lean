module

public import SingleControl.CollarResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Exponential bound for the full physical Laplacian
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open Real SingleControl.Cone.Rough
namespace Profile

variable {L R δ h c : ℝ} {Ω E : Set Plane} {f : Frame L} (p : Profile L R)

/-- The whole ambiently smooth approximate wave has Laplacian
O(h exp(-c d/h)) in the collar and zero source throughout the core. -/
theorem residual_estimate (b : Band f Ω E δ R) (hc : p.Rate c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ s, ∀ d ∈ Icc 0 δ,
      |laplace (p.physical f h) (f.chart s d)| ≤ M*h*exp (-(c*(d/h))) := by
  obtain ⟨M,hM,hm⟩ := p.sample_bound hc (p.continuous_residual f b c)
  refine ⟨M,hM,?_⟩
  intro h hh s d hd
  have hl := laplace_continuous ((p.smooth_physical b h).of_le (m := 2) (by simp))
  have hi : d ∈ closure (Ioo 0 δ) := by rwa [closure_Ioo b.tube.depth.ne]
  apply le_on_closure (s := Ioo 0 δ) (f := fun x => |laplace (p.physical f h) (f.chart s x)|)
    (g := fun x => M*h*exp (-(c*(x/h)))) _ _ _ hi
  · intro x hx
    have hz : toIcoMod f.length 0 s ∈ Icc 0 L := Ico_subset_Icc_self (toIcoMod_mem_Ico' _ _)
    rw [← reduce_label f s x]
    change |laplace (realize f R (p.F h)) (f.chart (toIcoMod f.length 0 s) x)| ≤ _
    have hj := b.tube.regular (toIcoMod f.length 0 s) x ⟨hx.1.le,by linarith [hx.1,hx.2]⟩
    rw [b.laplace_realize (p.repeats h) (p.smooth h) (p.off h) _ hx,
      p.laplace_identity f hh.1 c _ _ hj,abs_mul,abs_mul,abs_of_pos hh.1,abs_of_pos (exp_pos _),
      ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hm h hh _ hz x (Ioo_subset_Icc_self hx)) hh.1.le) (exp_pos _).le
  · exact (hl.comp (show Continuous (f.chart s) from
      continuous_iff_continuousAt.mpr (fun x => (f.dd s x).continuousAt))).abs.continuousOn
  · fun_prop

def source (f : Frame L) (h : ℝ) := fun x => laplace (p.physical f h) x / h^2

theorem envelope (b : Band f Ω E δ R) (hc : p.Rate c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h ∈ Ioc (0:ℝ) 1, Envelope f (closure Ω) E δ (h/c) K (p.source f h) := by
  obtain ⟨M,hM,hm⟩ := p.residual_estimate b hc
  have hc' := hc.1
  refine ⟨M/c,by positivity,?_⟩
  intro h hh
  have hh' := hh.1
  refine ⟨by positivity,by positivity,
    ((laplace_continuous ((p.smooth_physical b h).of_le (m := 2) (by simp))).div_const _).continuousOn,
    ?_,?_⟩
  · intro s d hd
    rw [source,abs_div,abs_of_pos (sq_pos_of_pos hh')]
    apply (div_le_div_of_nonneg_right (hm h hh s d hd) (sq_nonneg h)).trans_eq
    rw [show d/(h/c) = c*(d/h) by field_simp]
    field_simp
  · intro x hx
    rw [source,physical,b.laplace_core (p.off h) hx,zero_div,abs_zero]
    positivity

end Profile
end SingleControl.CollarWave
