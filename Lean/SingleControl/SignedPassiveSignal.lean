module
public import SingleControl.ConeHeatPacket
public import SingleControl.CalibrationSigned
public import SingleControl.CalibrationPacket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The nonzero-mean signal and the reversed passive drift -/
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


/-- The wall amplitude. The drift amplitude is its negative. -/
def gamma (b : ℝ → ℝ) (e ρ t : ℝ) := b (Cylinder.phase e ρ t) / ρ

theorem gamma_shift (hρ : 0 < ρ) (b : ℝ → ℝ) (e t : ℝ) :
    signal b 1 ρ (t - (e-ρ^2)) = gamma b e ρ t := by
  rw [signal_shift hρ,gamma]
  ring

theorem gamma_smooth (hb : ContDiff ℝ ∞ b) (e ρ : ℝ) :
    ContDiff ℝ ∞ (gamma b e ρ) :=
  (hb.comp (contDiff_const.add ((contDiff_id.sub contDiff_const).div_const _))).div_const _

theorem prep_smooth (hb : ContDiff ℝ ∞ b) (ρ : ℝ) :
    ContDiff ℝ ∞ (signal b 1 ρ) :=
  contDiff_const.mul (hb.comp (contDiff_id.div_const _))

theorem prep_off (hs : tsupport b ⊆ Ioo 0 1) (ρ : ℝ) :
    signal b 1 ρ =ᶠ[𝓝 0] 0 := by
  have hn : (0:ℝ) ∉ tsupport b := fun hx => (lt_irrefl _) (hs hx).1
  have ht : Tendsto (fun t : ℝ => t/ρ^2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.div_const (ρ^2)).tendsto 0
  filter_upwards [ht.eventually ((isClosed_tsupport b).isOpen_compl.mem_nhds hn)] with t h
  simp [signal,image_eq_zero_of_notMem_tsupport h]

theorem reverse_field (h : Cone.Passive.Field M Y) : Cone.Passive.Field (-M) (-Y) := by
  obtain ⟨Z,hZ,hdiv⟩ := h.multiplier
  refine ⟨h.smooth.neg,⟨-Z,?_,?_⟩,?_⟩
  · intro z
    filter_upwards [hZ z,Lp.coeFn_neg Z,Lp.coeFn_neg (M z)] with x hx hz hm
    change (-(M z)) x = _
    rw [hm,hz,Pi.neg_apply,Pi.neg_apply,hx,smul_neg]
  · intro q hq hk hs
    rw [inner_neg_right,hdiv q hq hk hs,neg_zero]
  intro z
  filter_upwards [h.acts z,Lp.coeFn_neg (M z)] with x hx hm
  change (-(M z)) x = _
  rw [hm,Pi.neg_apply,hx,Pi.neg_apply,show vector (-Y x) = -vector (Y x)
    from map_neg vectorEquiv _,smul_neg]

end SingleControl.Signed
