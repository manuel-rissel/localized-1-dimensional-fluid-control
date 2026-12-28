module
public import SingleControl.VanishingCut
public import Boundary.TimedArc
public import Boundary.Profiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An outward flow and a smooth clock for the last cut -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}


/-- The negative of the extended normal lift. -/
def reverse (f : Extension.Flow (closure Ω) ψ) :
    Switched.Generator (-f.Z) f.bounded.choose where
  Φ := fun t => f.Φ (-t)
  identity x := by simp [f.identity]
  add s t y := by rw [neg_add,f.group]
  joint := (f.joint.comp (contDiff_fst.neg.prodMk contDiff_snd)).differentiable (by simp)
  unit t x := (Switched.generator f le_rfl).unit (-t) x
  curve x t := by
    simpa only [Function.comp_def,Pi.neg_apply,neg_smul,one_smul] using
      (f.curve x (-t)).scomp t (hasDerivAt_id' t).neg
  bounded y := by rw [Pi.neg_apply,norm_neg]; exact f.bounded.choose_spec y

theorem reverse_smooth (f : Extension.Flow (closure Ω) ψ) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => (reverse f).Φ p.1 p.2) :=
  f.joint.comp (contDiff_fst.neg.prodMk contDiff_snd)

def clock (L t : ℝ) := L * ∫ s in (0:ℝ)..t, Profiles.ρ s

theorem clock_zero (L : ℝ) : clock L 0 = 0 := by simp [clock]

theorem clock_one (L : ℝ) : clock L 1 = L := by
  have h : (∫ s in (0:ℝ)..1, Profiles.ρ s) = ∫ s, Profiles.ρ s :=
    intervalIntegral.integral_eq_integral_of_support_subset
      (Profiles.ρ_support.subset.trans Ioo_subset_Ioc_self)
  rw [clock,h,Profiles.ρ_mass,mul_one]

theorem clock_deriv (L t : ℝ) : HasDerivAt (clock L) (L * Profiles.ρ t) t :=
  let h := Profiles.ρ_smooth.continuous
  (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_mul L

theorem clock_smooth (L : ℝ) : ContDiff ℝ ∞ (clock L) := by
  have hd : deriv (clock L) = fun t => L * Profiles.ρ t :=
    funext fun t => (clock_deriv L t).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (clock_deriv L t).differentiableAt,?_⟩
  rw [hd]
  exact contDiff_const.mul Profiles.ρ_smooth

theorem clock_mem (hL : 0 ≤ L) {t : ℝ} (ht : t ∈ Icc 0 1) :
    clock L t ∈ Icc 0 L := by
  have hm : Monotone (clock L) := monotone_of_deriv_nonneg
    (fun t => (clock_deriv L t).differentiableAt) (fun t => by
      rw [(clock_deriv L t).deriv]; exact mul_nonneg hL (Profiles.ρ_nonneg t))
  simpa only [clock_zero,clock_one,mem_Icc] using And.intro (hm ht.1) (hm ht.2)

def speed (Z : Plane → Plane) (L t : ℝ) (y : Plane) := (L*Profiles.ρ t) • vector (Z y)

theorem speed_smooth (hZ : ContDiff ℝ ∞ Z) (L : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => speed Z L p.1 p.2) :=
  (contDiff_const.mul (Profiles.ρ_smooth.comp contDiff_fst)).smul
    (vectorEquiv.contDiff.comp (hZ.comp contDiff_snd))

variable (g : Switched.Generator Z A)

theorem track_deriv (s t : ℝ) (y : Plane) :
    HasDerivAt (fun r => g.Φ (clock L r-clock L s) y)
      ((L*Profiles.ρ t) • Z (g.Φ (clock L t-clock L s) y)) t :=
  (g.curve y _).scomp t ((clock_deriv L t).sub_const _)

def timed (L : ℝ) (h : ContDiff ℝ ∞ (fun p : ℝ × Plane => g.Φ p.1 p.2)) :
    TimedFlow (speed Z L) where
  move s t := g.Φ (clock L t-clock L s)
  identity s y := by rw [sub_self,g.identity]
  group s t r y := by rw [← g.add,sub_add_sub_cancel]
  smooth := h.comp ((((clock_smooth L).comp contDiff_fst.snd).sub
    ((clock_smooth L).comp contDiff_fst.fst)).prodMk contDiff_snd)
  curve s y t := by
    have hd := vectorEquiv.hasFDerivAt.comp_hasDerivAt t (track_deriv g (L := L) s t y)
    rw [map_smul] at hd
    exact hd

end SingleControl.Cut
