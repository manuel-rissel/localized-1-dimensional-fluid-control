module
public import SingleControl.SignedPassiveSignal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Translated scalar solutions with an independent signed wall profile -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Cone.Passive
open Planar.WallData (read read_ae)
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {Y : Plane → Plane} {ζ : Plane → ℝ} {M : Scalar Ω →L[ℝ] H Ω}
  {Y₀ : H Ω} {L δ ρ e t : ℝ} {b ψ φ : ℝ → ℝ}
  {A E : Set Plane} {f : Frame L} {c : Arcs (interior A) Γ} {p : Densities c}
  {dom : Domain (interior A) Γ} {a : Setup f c p ψ}


/-- Normalize at time zero for a fixed radius, before choosing the stop time. -/
abbrev Heater (a : Setup f c p ψ) (b : ℝ → ℝ) (ρ : ℝ) :=
  Lifted (interior A) (ρ^2) (-a.M) (-a.Y) (signal b 1 ρ) a.ζ

theorem heater_exists (dom : Domain (interior A) Γ) (a : Setup f c p ψ)
    (hb : ContDiff ℝ ∞ b) (hs : tsupport b ⊆ Ioo 0 1) (hr : 0 < ρ) :
    Nonempty (Heater a b ρ) :=
  lifted dom (pow_pos hr 2) (reverse_field a.field) (prep_smooth hb ρ) (prep_off hs ρ) a.smooth

theorem prep_classical {M : Scalar (interior A) →L[ℝ] H (interior A)}
    (tube : Tube f A E δ) (hb : ContDiff ℝ ∞ b) (hs : tsupport b ⊆ Ioo 0 1) (hr : 0 < ρ)
    (hζ : ContDiff ℝ ∞ ζ) (hw : ∀ s, ζ (f.point s) = φ s)
    (a : Lifted (interior A) (ρ^2) M Y (signal b 1 ρ) ζ) (e : ℝ) :
    ClassicalFlow A Y b e ρ (elapsed e ρ a.value) ∧
    BoundaryData f (elapsed e ρ a.value) φ b e ρ := by
  have ha := prep_smooth hb ρ
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact (a.joint ha.continuous hζ.continuous).comp
      ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn
      (fun _ ht => ⟨elapsed_mem ht.1,closed_fluid tube ht.2⟩)
  · intro x hx
    rw [elapsed,sub_self]
    exact a.init (prep_off hs ρ).eq_of_nhds (closed_fluid tube hx)
  · exact fun _ ht x _ => (a.smooth hζ (elapsed_mem' ht)).differentiable (by simp) x
  · exact fun _ ht x _ => ((a.smooth hζ (elapsed_mem' ht)).fderiv_right
      (m := ∞) (by simp)).differentiable (by simp) x
  · intro t ht x hx
    have hd := (a.equation ha hζ (elapsed_mem' ht) hx).comp t
      ((hasDerivAt_id' t).sub_const (e-ρ^2))
    refine hd.congr_deriv ?_
    rw [mul_one,signal_shift hr]
    unfold elapsed
    ring
  · intro t ht s
    have hx : f.point s ∈ frontier (interior A) := by
      rw [tube.wall_interior,tube.wall]
      exact mem_range_self _
    rw [elapsed,a.wall (elapsed_mem ht) hx,hw,signal_shift hr]
    ring


variable (d : Heater a b ρ)

def heatQ (dom : Domain (interior A) Γ) (d : Heater a b ρ) (e t : ℝ) :=
  d.state dom a.smooth (t - (e-ρ^2))

def heatD (dom : Domain (interior A) Γ) (d : Heater a b ρ) (e t : ℝ) :=
  d.gradState dom a.smooth (t - (e-ρ^2))

theorem heatQ_cont (dom : Domain (interior A) Γ) (e : ℝ) (hb : ContDiff ℝ ∞ b) :
    ContinuousOn (heatQ dom d e) (Flux.times e ρ) :=
  (d.state_cont dom a.smooth (prep_smooth hb ρ).continuous).comp
    (continuous_id.sub continuous_const).continuousOn (fun _ ht => elapsed_mem ht)

theorem heatD_cont (dom : Domain (interior A) Γ) (e : ℝ) (hb : ContDiff ℝ ∞ b) :
    ContinuousOn (heatD dom d e) (Flux.times e ρ) :=
  (d.gradState_cont dom a.smooth (prep_smooth hb ρ).continuous).comp
    (continuous_id.sub continuous_const).continuousOn (fun _ ht => elapsed_mem ht)

end SingleControl.Signed
