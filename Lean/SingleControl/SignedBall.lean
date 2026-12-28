module
public import SingleControl.SignedSlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniformly short physical legs in a local region of tangency -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.CollarWave SingleControl.Pulse.Cartesian
open WavePacket WavePacket.Word
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 600000

variable {Ω Γ E N : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {m : Cut.OutwardLift p Y}
  {r t ε δ h u d θ L R T A : ℝ} {f : Frame L} {U K H₀ I : Set ℝ}
  {B : Inlet.Band p t} {q : Window B U u} {F : Finset (Separate.Probe I)}
  {e : Persistent dom B F U} {a : Aligned f c θ} {b : CollarWave.Band f Ω E δ R}
  {W : List (Leg q.levels)} {x y : Plane}


variable {w : Wall L U} {v : Action w f Ω} {D : Set Plane} {k : ℝ}

/-- The field outside the fluid has no uniform speed bound. Use the
stream on a safe ball to prove closed-fluid invariance before applying
the speed estimate at each first contact with the ball boundary. -/
theorem leg_distance (dom : Domain Ω Γ) (hk : 0 ≤ k) (hr : dist y x + k < r)
    (hy : y ∈ closure Ω)
    (hw : ∀ z ∈ frontier Ω, z ∈ ball x r → v.g.ψ z = 0)
    (hs : ∀ z ∈ closure Ω, dist z x ≤ r → ‖v.flow.Z z‖ ≤ k) :
    ∀ s : ℝ, |s| ≤ 1 → dist (v.flow.Φ s y) y ≤ k ∧ v.flow.Φ s y ∈ closure Ω := by
  have hg : v.flow.Z ∈ SingleControl.Chart.sources Ω (ball x r)ᶜ :=
    ⟨v.g,v.harmonic,fun z hz hn => hw z hz (not_not.mp hn),fun z hz => v.flow.agree z hz⟩
  have he : Disjoint (ball x r) (frontier Ω ∩ (ball x r)ᶜ) :=
    disjoint_compl_right.mono_right inter_subset_right
  have inv (t : ℝ) (ht : ∀ u, |u| ≤ |t| → v.flow.Φ u y ∈ ball x r) :=
    SingleControl.Chart.invariant v.flow dom hg isOpen_ball he hy ht
  have control (t : ℝ) (ht : |t| ≤ 1)
      (hc : ∀ u, |u| < |t| → v.flow.Φ u y ∈ ball x r) :
      dist (v.flow.Φ t y) y ≤ k := by
    by_cases hz : t = 0
    · simpa [hz,v.flow.identity] using hk
    have hd : ∀ u ∈ Ico (0:ℝ) 1, ‖v.flow.Z (v.path t y u)‖ ≤ k*1 := by
      intro u hu
      have hu' : |t*u| < |t| := by
        rw [abs_mul,abs_of_nonneg hu.1]
        exact mul_lt_of_lt_one_right (abs_pos.mpr hz) hu.2
      rw [mul_one]
      exact hs _ (inv _ (fun b hb => hc b (hb.trans_lt hu'))) (mem_ball.mp (hc _ hu')).le
    simpa [Action.path] using v.travel ht (right_mem_Icc.mpr zero_le_one) zero_lt_one hk hd
  let V := (fun s => v.flow.Φ s y) ⁻¹' ball x r
  have ho : IsOpen V := isOpen_ball.preimage
    (v.flow.joint.continuous.comp (continuous_id.prodMk continuous_const))
  have safe : ∀ t, |t| ≤ 1 → v.flow.Φ t y ∈ ball x r := by
    intro t ht
    by_contra hn
    have hp := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).inter_right ho.isClosed_compl
    obtain ⟨s,hm,hm'⟩ := hp.exists_isMinOn ⟨t,abs_le.mp ht,hn⟩ continuous_id.abs.continuousOn
    have hv := control s (abs_le.mpr hm.1) fun b hb => by
      by_contra h'
      exact hb.not_ge (hm' (show b ∈ Icc (-1:ℝ) 1 ∩ Vᶜ from
        ⟨abs_le.mp (hb.le.trans (abs_le.mpr hm.1)),h'⟩))
    exact hm.2 (mem_ball.mpr ((dist_triangle _ y _).trans_lt (by linarith)))
  exact fun s hs' => ⟨control s hs' (fun t ht => safe t (ht.le.trans hs')),
    inv s (fun t ht => safe t (ht.trans hs'))⟩

theorem ball_walk (dom : Domain Ω Γ) (hk : 0 ≤ k) {V : List (Action w f Ω)}
    (hr : dist y x + V.length*k < r) (hy : y ∈ closure Ω)
    (hw : ∀ v ∈ V, ∀ z ∈ frontier Ω, z ∈ ball x r → v.g.ψ z = 0)
    (hs : ∀ v ∈ V, ∀ z ∈ closure Ω, dist z x ≤ r → ‖v.flow.Z z‖ ≤ k) :
    Walk (-1) (closure Ω ∩ ball x r) V y (waves V y) := by
  induction V generalizing y with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero] at hr
    exact .nil ⟨hy,hr⟩
  | cons g V ih =>
    simp only [List.length_cons,Nat.cast_succ,add_mul,one_mul] at hr
    have hn : 0 ≤ V.length*k := by positivity
    have he := leg_distance dom hk (by linarith : dist y x + k < r) hy
      (hw g List.mem_cons_self) (hs g List.mem_cons_self)
    have step (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        g.path (-1) y t ∈ closure Ω ∩ ball x r := by
      have hz := he (-1*t) (by rw [neg_one_mul,abs_neg,abs_of_nonneg ht.1];exact ht.2)
      exact ⟨hz.2,mem_ball.mpr ((dist_triangle _ y _).trans_lt (by unfold Action.path; linarith [hz.1]))⟩
    have h₁ := Walk.leg g y step
    rw [Action.path,mul_one] at h₁
    have h₂ := he (-1) (by norm_num)
    refine h₁.append (ih ?_ h₂.2 (fun v hv => hw v (List.mem_cons_of_mem _ hv))
      (fun v hv => hs v (List.mem_cons_of_mem _ hv)))
    linarith [h₂.1,dist_triangle (g.flow.Φ (-1) y) y x]

end SingleControl.Signed
