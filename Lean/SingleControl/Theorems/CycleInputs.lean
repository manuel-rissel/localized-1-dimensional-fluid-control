module
public import SingleControl.Theorems.CycleEnergy

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # L² control of the two physical inputs under changes of amplitude -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary.Common
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace
open SingleControl.Reversal SingleControl.Pulse SingleControl.TransportBridge
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {a b d e t T κ δ σ w η ε L ν : ℝ} {A : Type} [TopologicalSpace A]
  {C D : A → ℝ → ℝ} {α β χ : ℝ → ℝ}

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ : ℝ → ℝ} {K : Type} [TopologicalSpace K] {B D' : K → ℝ → ℝ}


theorem trace_values {G : Signals c T} (h : JointTrace c φ α G) (hφ : Inlet.Trace c φ) :
    ∀ᵐ t ∂time T, G t = α t • (Cone.Inlet.trace_Lp hφ).toLp φ := by
  filter_upwards [h] with t ht
  apply Lp.ext
  filter_upwards [ht,Lp.coeFn_smul (α t) ((Cone.Inlet.trace_Lp hφ).toLp φ),
    (Cone.Inlet.trace_Lp hφ).coeFn_toLp] with y hy he he'
  rw [hy,he,Pi.smul_apply,smul_eq_mul,he']

theorem scalar_input {E : Type} [NormedAddCommGroup E] {G : Lp E 2 (time T)} {N : ℝ}
    (hN : 0 ≤ N) (hG : ∀ᵐ t ∂time T, ‖G t‖ = |α t - β t| * N) (hε : 0 < ε)
    (h : (∫ t, (α t - β t)^2 ∂time T) < ε^2) : ‖G‖ ≤ N*ε := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hN hε.le),Lp.norm_sq_eq_integral_norm_sq]
  calc
    _ = ∫ t, (α t - β t)^2 * N^2 ∂time T := by
      apply integral_congr_ae
      filter_upwards [hG] with t ht
      rw [ht,mul_pow,sq_abs]
    _ ≤ _ := by
      rw [integral_mul_const,mul_pow,mul_comm (N^2)]
      exact mul_le_mul_of_nonneg_right h.le (sq_nonneg _)

theorem drift_gap (hY : ProfileLift p Y) (dom : Domain Ω Γ) (T : ℝ) :
    ∃ R ≥ 0, ∀ (α β : ℝ → ℝ), Continuous α → Continuous β →
      ∀ ε > 0, (∫ t, (α t - β t)^2 ∂time T) < ε^2 →
        ∃ d : Lp ℝ 2 (time T),
          VelocityDistance (fun t => α t • Y) (fun t => β t • Y) d ∧ ‖d‖ ≤ R*ε := by
  obtain ⟨R,hR,hy⟩ := harmonic_bound dom hY
  refine ⟨R,hR,?_⟩
  intro α β hα hβ ε hε hdiff
  have hd : Continuous (fun z : Unit × ℝ => |α z.2 - β z.2| * R) :=
    ((hα.comp continuous_snd).sub (hβ.comp continuous_snd)).abs.mul continuous_const
  obtain ⟨d,_,he⟩ := joint_on_compact (time T) isCompact_Icc
    (ae_restrict_mem measurableSet_Icc) hd
  have hdist : ‖d ()‖ ≤ R*ε := by
    refine scalar_input hR ?_ hε hdiff
    filter_upwards [he ()] with t ht
    rw [ht,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) hR)]
  refine ⟨d (),?_,hdist⟩
  · filter_upwards [he ()] with t ht
    filter_upwards [hy,Lp.coeFn_smul (α t) Y,Lp.coeFn_smul (β t) Y] with x hx h₁ h₂
    change ‖_ - _‖ ≤ d () t
    rw [h₁,h₂,Pi.smul_apply,Pi.smul_apply,← sub_smul,norm_smul,ht]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

theorem wall_trace_values {G : Signals c T} (dom : Domain Ω Γ)
    (h : JointTrace c φ α G) (hφ : Inlet.Trace c φ) :
    ∀ᵐ t ∂time T, wallSignal dom c T G t =
      α t • (insertion dom c ((Cone.Inlet.trace_Lp hφ).toLp φ)) := by
  filter_upwards [wallSignal_ae dom G,trace_values h hφ] with t hg ht
  rw [hg,ht,map_smul]

def wall_difference (dom : Domain Ω Γ) (c : Arcs Ω Γ) (T : ℝ) (G H : Signals c T) : ℝ :=
  ‖wallSignal dom c T G - wallSignal dom c T H‖

theorem wall_estimate (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ)
    {G H : Signals c T} (hG : JointTrace c φ α G) (hH : JointTrace c φ β H)
    (hε : 0 < ε) (hdiff : (∫ t, (α t - β t)^2 ∂time T) < ε^2) :
    wall_difference dom c T G H ≤ ‖insertion dom c ((Cone.Inlet.trace_Lp hφ).toLp φ)‖*ε := by
  unfold wall_difference
  refine scalar_input (G := wallSignal dom c T G - wallSignal dom c T H)
    (norm_nonneg _) ?_ hε hdiff
  filter_upwards [wall_trace_values dom hG hφ,wall_trace_values dom hH hφ,
    Lp.coeFn_sub (wallSignal dom c T G) (wallSignal dom c T H)] with t hg hh ht
  rw [ht,Pi.sub_apply,hg,hh,← sub_smul,norm_smul,Real.norm_eq_abs]

theorem wall_modulus (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ) (T : ℝ) :
    ∃ N > 0, ∀ (α β : ℝ → ℝ) (G H : Signals c T),
      JointTrace c φ α G → JointTrace c φ β H →
      ∀ ε > 0, (∫ t, (α t - β t)^2 ∂time T) < ε^2 →
      wall_difference dom c T G H ≤ N * ε := by
  refine ⟨‖insertion dom c ((Cone.Inlet.trace_Lp hφ).toLp φ)‖+1,
    add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one,?_⟩
  intro α β G H hG hH ε hε hdiff
  exact (wall_estimate dom hφ hG hH hε hdiff).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le)

theorem input_modulus (dom : Domain Ω Γ) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (T : ℝ) :
    ∃ N > 0, ∀ (α β : ℝ → ℝ) (G H : Signals c T),
      Continuous α → Continuous β → JointTrace c φ α G → JointTrace c φ β H →
      ∀ ε > 0, (∫ t, (α t - β t)^2 ∂time T) < ε^2 →
        ∃ d : Lp ℝ 2 (time T),
          VelocityDistance (fun t => α t • Y) (fun t => β t • Y) d ∧
          wall_difference dom c T G H + ‖d‖ ≤ N*ε := by
  refine (drift_gap hY dom T).elim ?_
  intro R hd
  refine (wall_modulus dom hφ T).elim ?_
  intro U hu
  refine ⟨U+R,add_pos_of_pos_of_nonneg hu.1 hd.1,?_⟩
  intro α β G H hα hβ hG hH ε hε hdiff
  refine (hd.2 α β hα hβ ε hε hdiff).elim ?_
  intro d hdist
  refine ⟨d,hdist.1,?_⟩
  rw [add_mul]
  exact add_le_add (hu.2 α β G H hG hH ε hε hdiff) hdist.2

theorem bounded_drift (dom : Domain Ω Γ) (hY : ProfileLift p Y) [CompactSpace K]
    (hB : SignalsOn 0 T B) :
    ∃ M ≥ 0, ∀ (k : K) (β : ℝ → ℝ), Continuous β → (∀ t, |β t| ≤ |B k t|) →
      Velocity T M (fun t => β t • Y) := by
  obtain ⟨R,hR,hy⟩ := harmonic_bound dom hY
  have hc : Continuous (fun z : K × ℝ => B z.1 z.2) := by
    simpa only [iteratedDeriv_zero] using hB.joint 0
  obtain ⟨M,hM⟩ := (isCompact_univ.prod (isCompact_Icc (a := 0) (b := T))).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0 * R,mul_nonneg (le_max_right _ _) hR,fun k β hβ hb =>
    ⟨(hβ.smul continuous_const).aestronglyMeasurable,?_⟩⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  filter_upwards [hy,Lp.coeFn_smul (β t) Y] with x hx he
  rw [he,Pi.smul_apply,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul ((hb t).trans ((hM (k,t) ⟨mem_univ _,ht⟩).trans (le_max_left _ _)))
    hx (norm_nonneg _) (le_max_right _ _)

end SingleControl.ClearanceBridge.Vary.Common
