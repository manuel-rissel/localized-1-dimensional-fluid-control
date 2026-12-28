module

public import SingleControl.CollarJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Compact variables for uniform wave estimates
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open Real
namespace Profile

variable {L R δ h c s d : ℝ} (p : Profile L R)

/-- Retain a uniform factor exp(-c d/h) in all derivative estimates.
The remaining tail and the remaining tail times d/h are both bounded. -/
def Rate (c : ℝ) := 0 < c ∧ ∀ s ∈ Icc 0 L, 2*c ≤ p.V s

theorem rate : ∃ c, p.Rate c := by
  obtain ⟨u,hu,hv⟩ := (isCompact_Icc (a := 0) (b := L)).exists_forall_le'
    p.smV.continuous.continuousOn (a := 0) (fun x _ => p.decay x)
  exact ⟨u/2,half_pos hu,fun s hs => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hv s hs⟩

abbrev Sample := (Plane × ℝ) × Plane × Plane

def box (L δ c n : ℝ) : Set Sample :=
  ((Icc 0 L ×ˢ Icc 0 δ) ×ˢ Icc 0 1) ×ˢ
    (Icc 0 1 ×ˢ Icc 0 (1/c)) ×ˢ (Icc (-1) 1 ×ˢ Icc (-|n|) |n|)

theorem compact (L δ c n : ℝ) : IsCompact (box L δ c n) :=
  ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))

theorem jac {Ω E : Set Plane} {f : Frame L} (b : Band f Ω E δ R) (c : ℝ)
    (z : Sample) (hz : z ∈ box L δ c p.n) : 0 < f.J z.1.1.1 z.1.1.2 :=
  b.tube.regular _ _ ⟨hz.1.1.2.1,by linarith [hz.1.1.2.2,b.tube.depth]⟩

def sample (c h s d : ℝ) : Sample :=
  let e := exp (-(p.V s-c)*(d/h))
  (((s,d),h),(e,d/h*e),p.X (p.Q s/h),deriv p.X (p.Q s/h))

theorem in_box (hc : p.Rate c) (hh : h ∈ Ioc 0 1) (hs : s ∈ Icc 0 L)
    (hd : d ∈ Icc 0 δ) : p.sample c h s d ∈ box L δ c p.n := by
  have hu := div_nonneg hd.1 hh.1.le
  have hv : c ≤ p.V s - c := by linarith [hc.2 s hs]
  have hw := mul_nonneg (hc.1.le.trans hv) hu
  have he : exp (-(p.V s-c)*(d/h)) ≤ 1 :=
    exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr hw)
  refine ⟨⟨⟨hs,hd⟩,Ioc_subset_Icc_self hh⟩,
    ⟨⟨(exp_pos _).le,he⟩,mul_nonneg hu (exp_pos _).le,?_⟩,
    abs_le.mp (trig_bound _ _ _),abs_le.mp (trig_deriv_bound _ _ _)⟩
  change d/h * exp (-(p.V s-c)*(d/h)) ≤ 1/c
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) hc.1,one_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_right hv hu).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

theorem factor (c h s d : ℝ) :
    p.tail h s d = exp (-(c*(d/h))) * exp (-(p.V s-c)*(d/h)) := by
  unfold tail
  rw [← exp_add]
  congr 1
  ring

theorem sample_bound {B : Type} [SeminormedAddCommGroup B] {g : Sample → B}
    (hc : p.Rate c) (hg : ContinuousOn g (box L δ c p.n)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ s ∈ Icc 0 L, ∀ d ∈ Icc 0 δ,
      ‖g (p.sample c h s d)‖ ≤ M := by
  obtain ⟨M,hM⟩ := (compact _ _ _ _).exists_bound_of_continuousOn hg
  exact ⟨max M 0,le_max_right _ _,fun _ hh _ hs _ hd =>
    (hM _ (p.in_box hc hh hs hd)).trans (le_max_left _ _)⟩

end Profile
end SingleControl.CollarWave
