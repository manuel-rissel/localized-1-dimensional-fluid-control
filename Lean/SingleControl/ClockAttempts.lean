module
public import SingleControl.ClockMeasured
public import SingleControl.ClockAttemptsSpec
public import SingleControl.CollarClockTrial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Uniformly calibrated experiments for the actual single inlet -/
@[expose] public noncomputable section
namespace SingleControl.Clock
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open scoped ContDiff
set_option maxHeartbeats 1800000



open Planar.ArcControl SingleControl.JointWall SingleControl.Signed
open SingleControl.Cone.Passive
open SingleControl.Pulse.Cartesian.LocalPath (sampleFactor)
open SingleControl.Calibration (scaled scaled_eq Measured Channel Attempt)


theorem attempts : Attempts := by
  intro A E Γ dom c p L δ t u τ T M N α gain lo hi B J O R D K U I w ψ f
    tube v₀ B₀ j F e q a band prep m b₀ S a₀ b₁ s K₁ η ε l₀ K₃ P _ _ _ _ _ _ X F₀
    α₀ β₀ I₀ U₀ W G plan hD hT hη hε ha hab hbs hs hA hd _ hβ hoff hU hsmall
  let R₀ := T^6*gain
  have hG := plan.gain_pos
  have hr : 0 < R₀ := mul_pos (pow_pos hT 6) hG
  let d := netCost a₀ b₁ ((α+1)*T*gain) R₀ w
  have hS := ((ha.trans hab).trans hbs).trans hs
  have hsm : SmoothFamily α₀ := ⟨fun k => (hA.valid k).smooth,hA.joint⟩
  obtain ⟨H,hH,hα⟩ := hsm.uniform S
  obtain ⟨limit,hl,hl₀⟩ := levels_bounded a₀ d H S hH
  obtain ⟨Y₀,hY,hy⟩ := Calibration.profile_bound v₀.lift dom
  obtain ⟨slope,hslope⟩ := v₀.smooth_lift dom
  obtain ⟨M₁,_,hj⟩ := data_bounds X F₀
  obtain ⟨M₂,_,hm⟩ := derivative_bound
  let X₀ := max 1 (max M₁ (S*H+H*(4*M₂)))
  let C := max D (max Y₀ (max (limit*Y₀) (max R₀ (R₀*mass w))))
  have hdc : D ≤ C := le_max_left _ _
  have hc := hD.trans hdc
  have hYC : Y₀ ≤ C := le_max_of_le_right (le_max_left _ _)
  have hlC : limit*Y₀ ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hrC : max R₀ (R₀*mass w) ≤ C :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  let C₂ := limit*Y₀*‖curl (interior A)‖
  let N₀ := max M₁ (wallCost dom S limit M₁ v₀.q)
  let budget := sampleBudget dom v₀ limit slope C S X₀
  let κ := sampleFactor (1/4) budget
  have hk : 0 ≤ κ := by unfold κ sampleFactor; positivity
  have hc₂ : 0 ≤ C₂ := by unfold C₂; positivity
  obtain ⟨C₁,R₁,R₂,hl₁,hl₂,hest⟩ := estimates dom l₀ hS.le
    (show (0:ℝ) < 1/4 by positivity) hk hc hc₂ N₀
  obtain ⟨err,herr,hclose⟩ := level_limit a₀ b₁ R₀ d hA hU
  refine ⟨κ,C,C₁,C₂,R₁,R₂,err,hl₁,hl₂,herr,?_⟩
  filter_upwards [fine_clock hr hsmall H C a₀ b₁,hest,Mesh.fine_small dom (1/4) budget hc]
    with h hclock hests hfit
  intro n hn g
  obtain ⟨hh,hw,step,small⟩ := hclock
  have tm := timing ha (hbs.trans hs) hn hh (mul_pos hr hh) hw
  let σ := grid n a₀ h (mul_pos hr hh)
  have hB : ∀ k t, t ∈ Icc 0 S → |α₀ k t| ≤ H := fun k t ht => (hα k t ht).1
  have hL (k : P) := hl₀ tm (small n hn).1 (hsm.1 k).continuous (hB k)
  let A' (k : P) := level S a₀ (R₀*h) d σ (α₀ k)
  have hdiff (k : P) : ContDiff ℝ ∞ (A' k) := level_smooth (hsm.1 k)
  have hvar (k : P) (i : Fin n) : (∫ t in strip h σ i, |deriv (A' k) t|) ≤ X₀ :=
    (tm.adjusted_variation (hsm.1 k) _ (hB k) (fun t ht => (hα k t ht).2) hm i).trans
      (le_max_of_le_right (le_max_right _ _))
  choose r hr' using fun k => Calibration.amplitude_exists S (hdiff k).continuous
  choose op hop using fun k => Calibration.channel_exists dom hY hl hy (hdiff k).continuous
    (hr' k) (fun t ht => (Real.norm_eq_abs _).trans_le (hL k t ht))
  have htest := g.timed_trial (β := β₀) plan hT tm hA hd hβ hH hB hη
    (show 0 < ε/3 by positivity) (small n hn).2 X F₀
  refine htest.elim fun Z hz => hz.elim fun g₁ hg => hg.elim fun g₀ hgg => ?_
  obtain ⟨trial,hg₀,he,read⟩ := hgg
  refine ⟨σ,tm,⟨Z,trial,fun x => r x.2,fun x => hclose tm x.2 _ (hr' x.2),
    fun x => A' x.2,fun x => op x.2,?_⟩⟩
  rintro ⟨i,k⟩
  have hw₀ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hrC) hh.le
  have hw₁ : R₀*h*mass w ≤ C*h := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hrC) hh.le
  have hv := channel_speed (hdiff k).continuous hl (hL k) hy hlC
  have hb : ∀ᵐ x ∂volume.restrict (interior A), ‖v₀.Y₀ x‖ ≤ C :=
    hy.mono (fun _ h => h.trans hYC)
  have hf : ‖Cone.Rough.wallLoad dom 1 (F₀ i) (scaled v₀.q (r k))‖ ≤ N₀ :=
    (wall_size dom (hj i).2.1 (hr' k) (hL k)).trans (le_max_right _ _)
  exact Classical.choice (Timing.measured (β := β₀ k) (d := d) g.source tm
    (g.estimates C hdc).toPacketPassage (by unfold R₀; rw [mul_assoc])
    (fun j => hβ k _ (Ioo_subset_Icc_self (tm.inside j))) hc step hw₀ hw₁ hv hb (he k)
    (hsm.1 k) hl (hL k) (hvar k) (le_max_left _ _) (hg₀ k) hslope (read i k)
    ((hj i).2.2.trans (le_max_of_le_right (le_max_left _ _))) hfit (hop k)
    hbs.le (hoff k) hab.le ((hj i).1.trans (le_max_left _ _)) hf hests)

end SingleControl.Clock
