module

public import SingleControl.PulsePassive
public import SingleControl.PulseSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A scalar cell with a varying wall parameter

The amplitude and parameter are smooth functions of periodic arclength.
We build a classical comparison field and compute its tangential derivatives.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cylinder
open Set Real Filter Topology

variable {b a r : ℝ → ℝ} {L D t s z : ℝ}

structure Profiles (b a r : ℝ → ℝ) (L : ℝ) : Prop where
  length : 0 < L
  shape : Shape b
  smoothA : ContDiff ℝ (⊤ : ℕ∞) a
  smoothR : ContDiff ℝ (⊤ : ℕ∞) r
  periodicA : Function.Periodic a L
  periodicR : Function.Periodic r L

lemma periodic_bound {f : ℝ → ℝ} (hL : 0 < L) (hf : Continuous f)
    (hp : Function.Periodic f L) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |f s| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := L)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨C,(norm_nonneg _).trans (hC 0 ⟨le_rfl,hL.le⟩),fun x => ?_⟩
  have he := hp.zsmul (toIcoDiv hL 0 x) (toIcoMod hL 0 x)
  rw [toIcoMod_add_toIcoDiv_zsmul] at he
  rw [he,← Real.norm_eq_abs]
  exact hC _ (Ico_subset_Icc_self (toIcoMod_mem_Ico' hL x))

lemma periodic_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hp : Function.Periodic f L) : Function.Periodic (deriv f) L := by
  intro x
  have he : HasDerivAt (fun v => f (v+L)) (deriv f (x+L)) x := by
    simpa using! (hf (x+L)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const L)
  rw [show (fun v => f (v+L)) = f from funext hp] at he
  exact he.deriv.symm

namespace Profiles
variable (p : Profiles b a r L)

def H (t z q : ℝ) : ℝ := (p.shape.cells q).H t z
def approx (t s z : ℝ) := a s * p.H t z (r s)

lemma continuous_H : ContinuousOn (fun x : ℝ × ℝ × ℝ => p.H x.1 x.2.2 (r x.2.1)) (box D) := by
  obtain ⟨R,hR,hr⟩ := periodic_bound p.length p.smoothR.continuous p.periodicR
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    p.shape.smooth.continuous.continuousOn
  have hb : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ B := by simpa using hB
  have hn := (norm_nonneg _).trans (hB 0 ⟨le_rfl,zero_le_one⟩)
  intro x hx
  let q := r x.2.1
  let c := p.shape.cells q
  have hc : Continuous (fun y : ℝ × ℝ × ℝ => c.H y.1 y.2.2) :=
    c.cont.comp (continuous_fst.prodMk continuous_snd.snd)
  have hh : Tendsto (fun y : ℝ × ℝ × ℝ => |r y.2.1-q| * B * c.C * exp (R*B+2))
      (𝓝[box D] x) (𝓝 0) := by
    have h : Continuous (fun y : ℝ × ℝ × ℝ => |r y.2.1-q| * B * c.C * exp (R*B+2)) :=
      ((((p.smoothR.continuous.comp continuous_snd.fst).sub continuous_const).abs.mul
        continuous_const).mul continuous_const).mul continuous_const
    simpa only [q,sub_self,abs_zero,zero_mul] using h.continuousWithinAt (x := x)
      (s := box D) |>.tendsto
  have he : Tendsto (fun y : ℝ × ℝ × ℝ => p.H y.1 y.2.2 (r y.2.1) - c.H y.1 y.2.2)
      (𝓝[box D] x) (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hh
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hc' := c.nonneg
    exact (c.parameter_bound (p.shape.cells _) hn hb (hr y.2.1) hy.1 hy.2.2.1).trans
      (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr hy.2.2.1)))
  have hadd := he.add (hc.continuousWithinAt (x := x) (s := box D) |>.tendsto)
  simp only [sub_add_cancel,zero_add] at hadd
  exact hadd

lemma valid : Valid D L p.approx := by
  refine ⟨((p.smoothA.continuous.comp continuous_snd.fst).continuousOn.mul p.continuous_H),?_⟩
  intro _ _ _ _ x
  simp only [approx,p.periodicA x,p.periodicR x]

def ds (t s z : ℝ) :=
  deriv a s * p.H t z (r s) + a s * (deriv (p.H t z) (r s) * deriv r s)

def dss (t s z : ℝ) :=
  deriv (deriv a) s * p.H t z (r s) + deriv a s * (deriv (p.H t z) (r s) * deriv r s) +
  (deriv a s * (deriv (p.H t z) (r s) * deriv r s) +
    a s * (deriv (deriv (p.H t z)) (r s) * deriv r s * deriv r s +
      deriv (p.H t z) (r s) * deriv (deriv r) s))

lemma diff {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) (s : ℝ) :
    HasDerivAt (fun y => p.approx t y z) (p.ds t s z) s ∧
    HasDerivAt (fun y => p.ds t y z) (p.dss t s z) s := by
  obtain ⟨ha,ha'⟩ := contDiff_infty_iff_deriv.mp p.smoothA
  obtain ⟨hr,hr'⟩ := contDiff_infty_iff_deriv.mp p.smoothR
  have h : ContDiff ℝ (⊤ : ℕ∞) (p.H t z) :=
    (Cell.smooth_parameter p.shape.cells p.shape.smooth ht hz).1
  obtain ⟨hf,hf'⟩ := contDiff_infty_iff_deriv.mp h
  have hd := (hf (r s)).hasDerivAt.comp s (hr s).hasDerivAt
  have hdd := (((contDiff_infty_iff_deriv.mp hf').1 (r s)).hasDerivAt.comp s
    (hr s).hasDerivAt).fun_mul ((contDiff_infty_iff_deriv.mp hr').1 s).hasDerivAt
  exact ⟨(ha s).hasDerivAt.fun_mul hd,
    (((contDiff_infty_iff_deriv.mp ha').1 s).hasDerivAt.fun_mul hd).fun_add
      ((ha s).hasDerivAt.fun_mul hdd)⟩

def jet (D : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (s : ℝ) (hz : 0 < z) :
    Jet p.approx D t s z where
  time := a s * (p.shape.cells (r s)).Ht t z
  tangent := fun y => p.ds t y z
  normal := fun y => a s * (p.shape.cells (r s)).Hz t y
  ss := p.dss t s z
  zz := a s * ((p.shape.cells (r s)).Ht t z - r s*b t*(p.shape.cells (r s)).Hz t z)
  dt := ((p.shape.cells (r s)).time t ht z hz).const_mul _
  ds y := (p.diff (Ioo_subset_Icc_self ht) hz.le y).1
  dz y hy := ((p.shape.cells (r s)).space t (Ioo_subset_Icc_self ht) y hy.1).const_mul _
  dss := (p.diff (Ioo_subset_Icc_self ht) hz.le s).2
  dzz := ((p.shape.cells (r s)).pde t (Ioo_subset_Icc_self ht) z hz).const_mul _

end Profiles
end SingleControl.Pulse.Cylinder
