module

public import SingleControl.PulseChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A uniform coefficient bound from a physical arclength chart

Compactness of one period gives a single constant for all slot radii.
The derivative of the normal component of the prescribed drift is
computed by the chain rule before estimating it.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

namespace Frame
variable {L δ B : ℝ} (f : Frame L) {Y : Plane → Plane} {a b : ℝ → ℝ}

def VD (Y : Plane → Plane) (s d : ℝ) :=
  -dot (fderiv ℝ Y (f.chart s d) (-f.n s)) (f.n s)

lemma dV (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (s d : ℝ) :
    HasDerivAt (f.V Y s) (f.VD Y s d) d := by
  have h := (hY.differentiable (by simp) (f.chart s d)).hasFDerivAt.comp_hasDerivAt d (f.dd s d)
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt d h
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt d h
  exact ((h₁.mul_const (f.n s).1).fun_add (h₂.mul_const (f.n s).2)).neg

def total (Y : Plane → Plane) (s d : ℝ) :=
  |f.mu s d| + |f.beta s d| + |f.gamma s d| + |f.U Y s d| + |f.V Y s d| + |f.VD Y s d|

lemma period_total (Y : Plane → Plane) (d : ℝ) :
    Function.Periodic (fun s => f.total Y s d) L := by
  intro s
  have hk := periodic_deriv (contDiff_infty_iff_deriv.mp f.smoothK).1 f.periodK s
  simp only [total,mu,beta,gamma,U,V,VD,f.add_period,f.add_period_T,
    f.add_period_J,hk,f.periodN s,f.periodK s]

lemma bound_total (hδ : 0 < δ) (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hJ : ∀ s, ∀ d ∈ Icc 0 (2*δ), 0 < f.J s d) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ s, ∀ d ∈ Icc 0 (2*δ), f.total Y s d ≤ E := by
  let K : Set Plane := Icc 0 L ×ˢ Icc 0 (2*δ)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn (fun p : Plane => f.total Y p.1 p.2) K := by
    intro p hp
    have hd := hJ p.1 p.2 hp.2
    have h₁ := hY.continuous_fderiv (by simp)
    have h₂ := hY.continuous
    have h₃ := (contDiff_infty_iff_deriv.mp f.smoothK).2.continuous
    apply ContinuousAt.continuousWithinAt
    unfold total mu beta gamma U V VD dot J chart
    unfold J at hd
    fun_prop (disch := positivity)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨C,(norm_nonneg _).trans (hC (0,0)
    ⟨⟨le_rfl,f.length.le⟩,le_rfl,by dsimp; positivity⟩),fun s d hd => ?_⟩
  have he := (f.period_total Y d).zsmul (toIcoDiv f.length 0 s) (toIcoMod f.length 0 s)
  rw [toIcoMod_add_toIcoDiv_zsmul] at he
  rw [he]
  exact (le_abs_self _).trans (by
    simpa using hC (toIcoMod f.length 0 s,d)
      ⟨Ico_subset_Icc_self (toIcoMod_mem_Ico' f.length s),hd⟩)

def geometry (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hb : ∀ s, ∀ d ∈ Icc 0 (2*δ), f.total Y s d ≤ B) : Geometry (f.flux Y) δ B where
  diffusion := f.mu
  tangent := f.beta
  normal := f.gamma
  U := f.U Y
  V := f.V Y
  zero s := by simp [V,flux]
  bounds s d hd := by
    have hh := hb s d hd
    unfold total at hh
    have h₁ := abs_nonneg (f.mu s d)
    have h₂ := abs_nonneg (f.beta s d)
    have h₃ := abs_nonneg (f.gamma s d)
    have h₄ := abs_nonneg (f.U Y s d)
    have h₅ := abs_nonneg (f.V Y s d)
    have h₆ := abs_nonneg (f.VD Y s d)
    rw [(f.dV hY s d).deriv]
    refine ⟨by unfold mu; positivity,?_,?_,?_,?_,?_,(f.dV hY s d).differentiableAt,?_⟩ <;>
      linarith [le_abs_self (f.mu s d)]

lemma common_bound (hδ : 0 < δ) (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hJ : ∀ s, ∀ d ∈ Icc 0 (2*δ), 0 < f.J s d)
    (p : Profiles b a (f.flux Y) L) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ s, |a s| ≤ B) ∧ (∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ B) ∧
      (∀ s, ∀ t ∈ Icc (0:ℝ) 1, |a s * b t| ≤ B) ∧
      ∀ s, ∀ d ∈ Icc 0 (2*δ), f.total Y s d ≤ B := by
  obtain ⟨E,hE,he⟩ := f.bound_total hδ hY hJ
  obtain ⟨A,hA,ha⟩ := periodic_bound p.length p.smoothA.continuous p.periodicA
  obtain ⟨C,hc⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    p.shape.smooth.continuous.continuousOn
  have hC := (norm_nonneg _).trans (hc 0 ⟨le_rfl,zero_le_one⟩)
  simp only [Real.norm_eq_abs] at hc
  have hn := mul_nonneg hA hC
  refine ⟨E+A+C+A*C,by positivity,fun s => by linarith [ha s],
    fun t ht => by linarith [hc t ht],?_,fun s d hd => by linarith [he s d hd]⟩
  intro s t ht
  rw [abs_mul]
  exact (mul_le_mul (ha s) (hc t ht) (abs_nonneg _) hA).trans (by linarith)

end Frame
end SingleControl.Pulse.Cartesian
