module

public import SingleControl.CollarLipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Freezing the slowly varying weight at the incident point
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word Real SingleControl.Cone.Rough

variable {L R δ h d : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {z : Scale L} {l : Leg U}

open SingleControl.CollarWave.Basis Metric

namespace Projection
variable (P : Projection w z f R)

def Stable (Ω : Set Plane) (l : Leg U) (K : ℝ) := ∀ x ∈ Ω, ∀ x' ∈ Ω,
  ∀ y y' : Plane, 0 ≤ y.2 → 0 ≤ y'.2 →
  dist (l.velocity (P.B x) y) (l.velocity (P.B x') y') ≤ K * (dist x x' + dist y y')

theorem stable (b : Band f Ω E δ R) (l : Leg U) :
    ∃ K, 0 ≤ K ∧ P.Stable Ω l K := by
  let a := fun x => gain l (P.B x)
  have hs : ContDiff ℝ ∞ a := contDiff_const.mul ((l.a.smooth.comp P.smB.snd).mul P.smB.fst)
  obtain ⟨r,hr⟩ := b.tube.compact.isBounded.subset_closedBall (0:Plane)
  obtain ⟨K,hK⟩ := hs.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0:Plane) r) (isCompact_closedBall _ _)
  obtain ⟨M,hM⟩ := b.tube.compact.exists_bound_of_continuousOn hs.continuous.continuousOn
  let n := (l.n:ℝ)
  refine ⟨|M| * (n^2+n^2)+K*|n|,by positivity,?_⟩
  intro x hx x' hx' y y' hy hy'
  have h₁ : dist (a x) (a x') ≤ K * (dist x x' + dist y y') :=
    (hK.dist_le_mul _ (hr (subset_closure hx)) _ (hr (subset_closure hx'))).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right dist_nonneg) K.coe_nonneg)
  have h₂ : dist (modeField n l.sine y) (modeField n l.sine y') ≤
      (n^2+n^2) * (dist x x' + dist y y') :=
    (mode_lip n l.sine hy hy').trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dist_nonneg) (by positivity))
  rw [formula,formula,add_mul]
  refine (dist_triangle _ (a x • modeField n l.sine y') _).trans (add_le_add ?_ ?_)
  · rw [mul_assoc]
    exact (dist_smul_le _ _ _).trans
      (mul_le_mul ((hM x (subset_closure hx)).trans (le_abs_self _)) h₂ dist_nonneg (abs_nonneg _))
  rw [dist_eq_norm,← sub_smul,norm_smul,← dist_eq_norm,mul_right_comm]
  exact mul_le_mul h₁ (mode_le _ _ hy') (norm_nonneg _) (by positivity)

end Projection

structure Suitable (P : Projection w z f R) (h K : ℝ) (l : Leg U) (A : Action w f Ω) : Prop where
  stable : P.Stable Ω l K
  speed : ∀ x ∈ Ω, ‖A.flow.Z x‖ ≤ K*h
  away : ∀ x ∈ Ω, ∀ r ∈ Ioc (0:ℝ) 1, x ∉ inner f r → ‖A.flow.Z x‖ ≤ K*h^2/r
  wave : ∀ x ∈ Ω, x ∈ shell f (R/4) → ‖P.rate h A.flow.Z x - P.localModel l h x‖ ≤ K*h

variable {P : Projection w z f R} {A : Action w f Ω} {K M : ℝ}

theorem Suitable.mono (e : Suitable P h K l A) (hh : 0 < h) (he : K ≤ M) :
    Suitable P h M l A := by
  have hm := mul_le_mul_of_nonneg_right he hh.le
  refine ⟨fun x hx u hu y v hy hv => (e.stable x hx u hu y v hy hv).trans
      (mul_le_mul_of_nonneg_right he (by positivity)),
    fun x hx => (e.speed x hx).trans hm,?_,fun x hx hr => (e.wave x hx hr).trans hm⟩
  intro x hx r hr ho
  exact (e.away x hx r hr ho).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (sq_nonneg _)) hr.1.le)

theorem Projection.suitable (P : Projection w z f R) (b : Band f Ω E δ R)
    (dom : Domain Ω Γ) (ha : w.Matches z (tsupport l.a.toFun)) (m : Major l) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ A : Action w f Ω, A.coeff = m.coeff h →
      Suitable P h K l A := by
  obtain ⟨χ⟩ := b.cutoff
  obtain ⟨B,hB,hb⟩ := (w.packet z χ l ha).bounds b
  obtain ⟨C,hC,hc⟩ := major_correction b dom z χ ha m
  obtain ⟨D,hD,hd⟩ := P.band_wave b dom χ ha m
  obtain ⟨M,hM,hm⟩ := P.stable b l
  let K := max M (max (C+B) D)
  have h₁ : C+B ≤ K := le_max_of_le_right (le_max_left _ _)
  have h₂ : D ≤ K := le_max_of_le_right (le_max_right _ _)
  refine ⟨K,hM.trans (le_max_left _ _),?_⟩
  filter_upwards [hc,hd,eventually_small] with h hu hv hh
  intro A he
  have hp := hh.1
  refine ⟨fun x hx y hy u v h₀ h₁ => (hm _ hx _ hy _ _ h₀ h₁).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),?_,?_,
    fun x hx hr => (hv A he x hx hr).trans (mul_le_mul_of_nonneg_right h₂ hp.le)⟩
  · intro x hx
    refine (norm_le_norm_sub_add _ _).trans
      ((add_le_add (hu A he x hx) (hb h hh x hx).1).trans ?_)
    apply le_trans _ (mul_le_mul_of_nonneg_right h₁ hp.le)
    rw [add_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (show h^2 ≤ h by rw [sq]; exact mul_le_of_le_one_right hp.le hh.2) hC) _
  intro x hx r hr ho
  refine (norm_le_norm_sub_add _ _).trans
    ((add_le_add (hu A he x hx) ((hb h hh x hx).2 r hr.1 ho)).trans ?_)
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)) hr.1.le)
  rw [add_mul,add_div]
  exact add_le_add_left (le_div_self (by positivity) hr.1 hr.2) _

end SingleControl.CollarWave
