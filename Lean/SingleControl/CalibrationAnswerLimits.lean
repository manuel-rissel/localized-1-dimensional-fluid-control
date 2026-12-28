module
public import SingleControl.CalibrationAnswer
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Limits of the effective endpoints for moving parameters -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1500000

open Planar.ArcControl

variable {A Γ E : Set Plane} {L K δ s T a b μ C H₀ : ℝ} {f : Frame L} {c : Arcs (interior A) Γ}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {B D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {e : Wall L} {y z : Cone.Rough.BoundaryData c}
  {u r : Lp ℝ 2 (time T)} {Y : H (interior A)} {α β : ℝ → ℝ}
  {M N : Scalar (interior A) →L[ℝ] H (interior A)}

variable {X : ℕ → Solenoidal (interior A)} {J : ℕ → Reset.Drive (interior A) T} {U R : ℕ → Lp ℝ 2 (time T)}
  {B' D' : ℕ → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T} {e' : ℕ → Wall L}
  {M' : ℕ → Scalar (interior A) →L[ℝ] H (interior A)} {μ' : ℕ → ℝ} {α' : ℕ → ℝ → ℝ}

theorem answer_continuous (q : Answer tube dom l s x j y z u r B D e)
    (q' : ∀ n, Answer tube dom l s (X n) (J n) y z (U n) (R n) (B' n) D e)
    (hs : 0 < s) (hT : s < T) (hy : ∀ᵐ x ∂volume.restrict (interior A), ‖Y x‖ ≤ H₀)
    (h : Channel Y α u B C) (h' : ∀ n, Channel Y (α' n) (U n) (B' n) C)
    (hw : Transported D (window a b μ M N))
    (hx : Tendsto (fun n => (X n).val) atTop (𝓝 x.val)) (hj : Tendsto J atTop (𝓝 j))
    (hu : Tendsto U atTop (𝓝 u)) (hr : Tendsto R atTop (𝓝 r)) :
    Tendsto (fun n => (q' n).endValue) atTop (𝓝 q.endValue) := by
  have hv := force_limit dom hj ((scaled_limit y hu).add (scaled_limit z hr))
  have hh := scaled_limit ((wallLoad tube dom e).comp (curl (interior A))) hr
  exact stable_terminal dom hs hT hx (hv.add hh)
    (fun n => gap_right ((h' n).distance h hy) D) (channel_zero hu H₀)
    tendsto_const_nhds (fun n => drift_add (window_bound hw) (h' n).bound)
    (fun n => (q' n).combined) q.combined hj (fun n => (q' n).final) q.final

theorem answer_target {z₀ : Scalar (interior A)} {g : Signals c T} {C' : ℝ}
    (q' : ∀ n, Answer tube dom l s (X n) (J n) y z (U n) (R n) (B' n) (D' n) (e' n))
    (hs : 0 < s) (hT : s < T) (hy : ∀ᵐ x ∂volume.restrict (interior A), ‖Y x‖ ≤ H₀)
    (h : Channel Y α u B C) (h' : ∀ n, Channel Y (α' n) (U n) (B' n) C')
    (hw : ∀ n, Transported (D' n) (window a b (μ' n) (M' n) N))
    (hx : Tendsto (fun n => (X n).val) atTop (𝓝 x.val)) (hj : Tendsto J atTop (𝓝 j))
    (hu : Tendsto U atTop (𝓝 u)) (hr : Tendsto R atTop (𝓝 r))
    (hg : g = scaled y u + scaled z r) (hi : JointWall.Idle s α g)
    (hz : JointWall.Reads dom Y x j α g z₀)
    (he : Tendsto e' atTop (𝓝 0)) (hm : Tendsto (fun n => ‖M' n + μ' n • N‖) atTop (𝓝 0)) :
    Tendsto (fun n => (q' n).endValue) atTop (𝓝 z₀) := by
  obtain ⟨L₀,hn,ht⟩ := h.physical
  refine (read_path hn ht hz hi hs.le l).elim ?_
  intro w h₁
  refine h₁.elim ?_
  intro W h₂
  have hv := force_limit dom hj ((scaled_limit y hu).add (scaled_limit z hr))
  subst g
  obtain ⟨R₀,hR₀⟩ := (Metric.isBounded_range_of_tendsto R hr).exists_norm_le
  refine Tendsto.mono_right ?_ (le_of_eq (congrArg nhds h₂.2.2))
  exact angle_terminal tube hs hT hx hv he (fun n => hR₀ _ (mem_range_self n))
    (fun n => (h' n).distance h hy) (channel_zero hu H₀) (fun n => (h' n).bound)
    hw hm (fun n => (q' n).combined) h₂.1 hj (fun n => (q' n).final) h₂.2.1

end SingleControl.Calibration
