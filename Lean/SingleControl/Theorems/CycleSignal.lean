module
public import SingleControl.Theorems.CycleFlatten

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth dependence of the flattened controls and their exact fluxes -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary.Common
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace
open SingleControl.Reversal SingleControl.Pulse SingleControl.TransportBridge
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {a b d e t T κ δ σ w η ε L ν : ℝ} {A : Type} [TopologicalSpace A]
  {C D : A → ℝ → ℝ} {α β χ : ℝ → ℝ}


theorem joint_product {n : ℕ}
    (hC : ∀ i, ContDiff ℝ ∞ (C i)) (hD : ∀ i, ContDiff ℝ ∞ (D i))
    (hc : ∀ j ≤ n, Continuous (fun q : A × ℝ => iteratedDeriv j (C q.1) q.2))
    (hd : ∀ j ≤ n, Continuous (fun q : A × ℝ => iteratedDeriv j (D q.1) q.2)) :
    Continuous (fun q : A × ℝ => iteratedDeriv n (C q.1 * D q.1) q.2) := by
  refine (continuous_finsetSum (Finset.range (n+1)) (fun i hi =>
    (continuous_const (y := (n.choose i : ℝ))).mul
      (hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) |>.mul
      (hd (n-i) (Nat.sub_le _ _)))).congr ?_
  intro u
  exact (iteratedDeriv_mul (n := n)
    ((hC u.1).of_le (by simp)).contDiffAt ((hD u.1).of_le (by simp)).contDiffAt).symm

theorem joint_primitive (h : SignalsOn a b C) :
    Continuous (fun q : A × ℝ => Pulse.primitive (C q.1) q.2) := by
  have he : Continuous (fun q : A × ℝ => C q.1 q.2) := by
    simpa only [iteratedDeriv_zero] using h.joint 0
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun u : A × ℝ => C u.1) (he.comp (continuous_fst.fst.prodMk continuous_snd))
    continuous_snd

theorem joint_comp (h : SignalsOn a b C) (n : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fun q : A × ℝ => iteratedDeriv n (f ∘ Pulse.primitive (C q.1)) q.2) := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero,Function.comp_apply]
    exact hf.continuous.comp (joint_primitive h)
  | succ n =>
    have hd := contDiff_infty_iff_deriv.mp hf
    have he (i : A) : deriv (f ∘ Pulse.primitive (C i)) = (deriv f ∘ Pulse.primitive (C i)) * C i := by
      funext t
      exact (((hd.1 _).hasDerivAt).comp t (primitive_deriv (h.smooth i).continuous _)).deriv
    simp only [iteratedDeriv_succ',he]
    exact joint_product (C := fun i => deriv f ∘ Pulse.primitive (C i))
      (fun i => hd.2.comp (primitive_smooth (h.smooth i))) h.smooth
      (fun j hj => ih j (Nat.lt_succ_of_le hj) _ hd.2) (fun j _ => h.joint j)

theorem Mask.family (h : Mask κ δ χ) (hC : SignalsOn a b C) :
    SignalsOn a b (fun i => trim χ (C i)) := by
  obtain ⟨J,hJ,hj,hj'⟩ := hC.common
  refine ⟨fun i => h.smooth_trim (hC.smooth i),
    ⟨J,hJ,hj,fun i => (trim_support _ _).trans (hj' i)⟩,fun n => ?_⟩
  have hf : ContDiff ℝ ∞ (fun x => 1 - χ x) := contDiff_const.sub h.smooth
  exact joint_product (C := fun i => (fun x => 1 - χ x) ∘ Pulse.primitive (C i)) (D := C)
    (fun i => hf.comp (primitive_smooth (hC.smooth i))) hC.smooth
    (fun j _ => joint_comp hC j _ hf) (fun j _ => hC.joint j)

theorem Mask.trim_piece (h : Mask κ δ χ) (hp : Piece a b w e α) :
    Piece a b (flatten χ w) e (trim χ α) := by
  refine ⟨h.smooth_trim hp.smooth,
    IsCompact.of_isClosed_subset hp.compact (isClosed_tsupport _) (trim_support _ _),
    (trim_support _ _).trans hp.support,?_,?_⟩
  · rw [h.primitive_trim hp.smooth,hp.total]
  intro t ht
  rw [h.primitive_trim hp.smooth]
  exact (h.flatten_abs _).trans (hp.bound _ ht)

theorem Mask.trim_window (h : Mask κ δ χ) (hw : Window a b L η α) (hL : 0 ≤ L) :
    Window a b L η (trim χ α) := by
  have hp := h.trim_piece hw.piece
  rw [h.flatten_left (neg_nonpos.mpr hL)] at hp
  refine ⟨hp,fun t ht => ?_⟩
  rw [h.primitive_trim hw.piece.smooth]
  exact (h.flatten_le _).trans (hw.upper _ ht)

theorem trim_join (χ : ℝ → ℝ) (hα : Piece a b 0 e α) (hβ : Piece b d w η β)
    (hb : 0 ≤ b) : trim χ (α + β) = trim χ α + trim χ β := by
  funext t
  simp only [Pi.add_apply,trim,Mesh.primitive_sum hα.smooth.continuous hβ.smooth.continuous]
  rcases le_total t b with ht | ht
  · rw [hβ.left ht,hβ.prior hb ht,add_zero,add_zero,mul_zero,add_zero]
  · rw [hα.right ht,hα.post ht,zero_add,zero_add,mul_zero,zero_add]

end SingleControl.ClearanceBridge.Vary.Common
