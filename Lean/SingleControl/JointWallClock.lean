module
public import SingleControl.JointWallBalanced

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Viscosity scaling for admissible compact control families -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


open scoped InnerProductSpace
variable {ν : ℝ} {A : K → ℝ → ℝ}


/-- Physical amplitude corresponding to a viscosity-one signal. -/
def amplitude (ν : ℝ) (α : ℝ → ℝ) (t : ℝ) := ν * α (ν*t)

theorem amplitude_support (hν : 0 < ν) {I : Set ℝ} (hi : tsupport α ⊆ I) :
    tsupport (amplitude ν α) ⊆ (fun t => t/ν) '' I := by
  intro t ht
  have hs := tsupport_mul_subset_right (f := fun _ => ν) (g := fun t => α (ν*t)) ht
  have he := tsupport_comp_subset_preimage α
    (continuous_const.mul continuous_id : Continuous (fun t : ℝ => ν*t)) hs
  exact ⟨ν*t,hi he,mul_div_cancel_left₀ _ hν.ne'⟩

theorem amplitude_family (hν : 0 < ν) (hA : Family K (ν*T) (ν*b) η A) :
    Family K T b η (fun k => amplitude ν (A k)) := by
  obtain ⟨J,hJ,hj,hs⟩ := hA.common
  have hc := hJ.image (continuous_id.div_const ν : Continuous (fun t : ℝ => t/ν))
  have hi : (fun t => t/ν) '' J ⊆ Ioo b T := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨(lt_div_iff₀' hν).mpr (hj ht).1,(div_lt_iff₀' hν).mpr (hj ht).2⟩
  refine ⟨?_,⟨_,hc,hi,fun k => amplitude_support hν (hs k)⟩,?_⟩
  · intro k
    have h := hA.valid k
    refine ⟨contDiff_const.mul (h.smooth.comp (contDiff_const.mul contDiff_id)),
      hc.of_isClosed_subset (isClosed_tsupport _) (amplitude_support hν (hs k)),
      (amplitude_support hν (hs k)).trans hi,?_,?_⟩
    · exact (Pulse.rescale_primitive hν (A k) T).trans h.zero
    intro t ht
    change |Pulse.primitive (fun s => ν * A k (ν*s)) t| < η
    rw [Pulse.rescale_primitive hν]
    exact h.small _ ⟨mul_nonneg hν.le ht.1,mul_le_mul_of_nonneg_left ht.2 hν.le⟩
  intro n
  have h := (hA.joint n).comp
    (continuous_fst.prodMk (continuous_const.mul continuous_snd) :
      Continuous (fun r : K × ℝ => (r.1,ν*r.2)))
  apply (continuous_const.mul (continuous_const.mul h) :
    Continuous (fun r : K × ℝ => ν * (ν^n * iteratedDeriv n (A r.1) (ν*r.2)))).congr
  rintro ⟨k,t⟩
  unfold amplitude
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul
    ((hA.valid k).smooth.of_le (by simp)) ν]
  rfl

/-- Time test on the accelerated clock. -/
def slow (ν : ℝ) (α : ℝ → ℝ) (t : ℝ) := α (t/ν)

theorem slow_test (hν : 0 < ν) (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hi : tsupport α ⊆ Ioo 0 T) : ContDiff ℝ ∞ (slow ν α) ∧
    HasCompactSupport (slow ν α) ∧ tsupport (slow ν α) ⊆ Ioo 0 (ν*T) ∧
    ∀ t, deriv (slow ν α) (ν*t) = deriv α t / ν := by
  have hj : tsupport (slow ν α) ⊆ (fun t => ν*t) '' tsupport α := by
    intro t ht
    exact ⟨t/ν,tsupport_comp_subset_preimage α (continuous_id.div_const ν) ht,
      mul_div_cancel₀ t hν.ne'⟩
  have hk := IsCompact.image (s := tsupport α) hc
    (continuous_const.mul continuous_id : Continuous (fun t : ℝ => ν*t))
  refine ⟨hα.comp (contDiff_id.div_const _),hk.of_isClosed_subset (isClosed_tsupport _) hj,
    hj.trans ?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨mul_pos hν (hi ht).1,mul_lt_mul_of_pos_left (hi ht).2 hν⟩
  intro t
  have hd := (hα.differentiable (by simp) (ν*t/ν)).hasDerivAt.comp (ν*t)
    ((hasDerivAt_id' (ν*t)).div_const ν)
  change deriv (α ∘ fun x => x / ν) (ν * t) = _
  rw [hd.deriv,mul_div_cancel_left₀ _ hν.ne']
  ring

end SingleControl.JointWall
