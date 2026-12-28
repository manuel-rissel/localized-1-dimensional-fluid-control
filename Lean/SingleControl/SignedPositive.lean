module
public import SingleControl.SignedMove

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positive probes from the one-sided pulse cone -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}


open SingleControl.Wall
variable {q α : ℝ → ℝ} {d η σ T : ℝ} {g : Signals c d}

/-- The sign restriction is on the level multiplier, not the profile. -/
def Positive (p : Densities c) (φ q : ℝ → ℝ) :=
  ∃ H : ℝ → ℝ, Measurable H ∧ (∀ s, 0 ≤ H s) ∧ ∀ y, q y = φ y * H (p.u y)

theorem Positive.mul (h : Positive p φ q) (ha : 0 ≤ a) : Positive p φ (a • q) := by
  obtain ⟨H,hm,hn,he⟩ := h
  refine ⟨fun y => a*H y,measurable_const.mul hm,fun y => mul_nonneg ha (hn y),?_⟩
  intro y
  rw [Pi.smul_apply,smul_eq_mul,he]
  ring

theorem Positive.nonzero (h : Positive p φ q) (hne : ∃ y, φ y ≠ 0) :
    ∃ y, (φ+q) y ≠ 0 := by
  obtain ⟨y,hy⟩ := hne
  obtain ⟨H,_,hn,he⟩ := h
  refine ⟨y,?_⟩
  rw [Pi.add_apply,he,← mul_one (φ y),mul_assoc,one_mul,← mul_add]
  exact mul_ne_zero hy (add_pos_of_pos_of_nonneg zero_lt_one (hn _)).ne'

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
  {X Z : C(S,Scalar Ω)} {F : C(S,Drive Ω T)} {f : C(S,Drive Ω d)}

theorem cone_positive (h : ConeRealization dom p Y φ) (hφ : Inlet.Trace c φ)
    (hq : Positive p φ q) (hd : 0 < d) (hη : 0 < η) (he : 0 < ε)
    (X : C(S,Solenoidal Ω)) (f : C(S,Drive Ω d)) (hα : Control d d α)
    (hn : ∀ t, 0 ≤ α t) (hg : JointTrace c (φ+q) α g) :
    ∃ B : Unit → ℝ → ℝ, Realizes dom Y φ X f (fun _ => α)
      (ContinuousMap.const Unit g) B η ε := by
  obtain ⟨G,hG⟩ := joint_trace hφ hα.smooth.continuous d
  have hi : tsupport α ⊆ Ioo 0 d := by simpa only [sub_self] using hα.support
  have hoff : ∀ᵐ t ∂time d, t ∉ tsupport α → (g-G) t = 0 := by
    filter_upwards [hg,hG,Lp.coeFn_sub g G] with t ht ht' ht'' hn'
    have ha := image_eq_zero_of_notMem_tsupport hn'
    rw [ht'',Pi.sub_apply,trace_zero ht ha,trace_zero ht' ha,sub_zero]
  have hc : ∀ᵐ t ∂time d, (g-G) t ∈ (Cone.Inlet.directions p φ).carrier := by
    obtain ⟨H,hm,hp,he⟩ := hq
    filter_upwards [hg,hG,Lp.coeFn_sub g G] with t ht ht' ht''
    rw [ht'',Pi.sub_apply]
    refine (Cone.Inlet.mem p hφ _).mpr
      ⟨fun r => α t * H r,measurable_const.mul hm,fun r => mul_nonneg (hn _) (hp _),?_⟩
    filter_upwards [ht,ht',Lp.coeFn_sub (g t) (G t)] with y hy hy' hy''
    rw [hy'',Pi.sub_apply,hy,hy',Pi.add_apply,he]
    ring
  have hr := h hd hη he X f (one_background hα) (ContinuousMap.const Unit G)
    (ContinuousMap.const Unit (g-G)) (fun _ => hG)
    (fun _ => hc) hα.compact hi (fun _ => hoff)
  rw [show ContinuousMap.const Unit G + ContinuousMap.const Unit (g-G) =
    ContinuousMap.const Unit g by ext1; exact add_sub_cancel _ _] at hr
  exact hr

theorem realize_positive (h : ConeRealization dom p Y φ) (hq : Positive p φ q)
    (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ)
    (ha : 0 ≤ a) (hd : 0 < d) (hσ : 0 < σ) (hε : 0 < ε)
    (hf : ∀ k, ⇑(f k) =ᵐ[time d] fun t => F k (a+t))
    {r : Margin d} (hr : 0 < r.val)
    (hg : JointTrace c (φ+q) (padded Cone.Transition.ψ σ d r) g)
    (hZ : ∀ k, Reads dom Y (recover dom (X k)) (f k) (padded Cone.Transition.ψ σ d r)
      g (Z k)) :
    ∃ W, Takes dom c Y φ a (a+d) σ (σ+σ) F X W ∧ ∀ k, ‖W k-Z k‖ < ε := by
  have hn (t : ℝ) : 0 ≤ padded Cone.Transition.ψ σ d r t :=
    mul_nonneg (div_nonneg hσ.le (span_pos hd r).le) (Cone.Transition.nonneg _)
  obtain ⟨B,hB⟩ := cone_positive h hφ hq hd hσ hε ((recover dom).comp X) f
    (density_push.control σ hd hr) hn hg
  exact piece_of_realizes hB hY hφ ha hd hf
    (density_push.pad_mass _ hd r) (fun t ht =>
      (density_push.pad_bound _ hd r t ht).trans_eq (abs_of_pos hσ)) hZ

end SingleControl.Signed
