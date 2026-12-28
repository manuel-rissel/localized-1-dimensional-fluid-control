module
public import SingleControl.SignedPassiveWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous control of the common signed packet and all modulations -/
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

variable {ι : Type} [Fintype ι] {u : ι → ℝ} {g : ι → ℝ → ℝ} {q : ℝ → ℝ}
    {prep : Calibration.Preparation b} {T B B₁ K O R M C d h ℓ : ℝ}
    {gain lo hi τ r : ℝ} {V : Plane → Plane}


/-- B₁ bounds the spatial inputs. B and K include the temporal shape,
geometry, decay and the allowed modulation height O. -/
structure PrepBounds (f : Frame L) (δ : ℝ) (V : Plane → Plane)
    (prep : Calibration.Preparation b) (B₁ O B K : ℝ) : Prop where
  nn : 0 ≤ B
  geom : ∀ s, ∀ d ∈ Icc 0 (2*δ), f.total (-V) s d ≤ B
  bound : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ B
  decay : Calibration.Decay prep B K
  decay_nn : 0 ≤ K
  scales : max 1 O * B₁ ≤ B
  product : ∀ t ∈ Icc (0:ℝ) 1, max 1 O * B₁ * |b t| ≤ B

theorem prep_bounds (tube : Tube f A E δ) (hv : ContDiff ℝ ∞ V)
    (prep : Calibration.Preparation b) (hb : 0 ≤ B₁) (O : ℝ) :
    ∃ B K, PrepBounds f δ V prep B₁ O B K := by
  obtain ⟨G,hG,hg⟩ := f.bound_total tube.depth hv.neg tube.regular
  obtain ⟨H,h⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    prep.smooth.continuous.continuousOn
  have hH := (norm_nonneg _).trans (h 0 ⟨le_rfl,zero_le_one⟩)
  simp only [Real.norm_eq_abs] at h
  let N := max 1 O * B₁
  have hn : 0 ≤ N := mul_nonneg (zero_le_one.trans (le_max_left _ _)) hb
  let B := G + H + N + N*H
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨K,hK,hk⟩ := prep.decay hB
  refine ⟨B,K,hB,fun s d hd => (hg s d hd).trans ?_,
    fun t ht => (h t ht).trans ?_,hk,hK,?_,fun t ht =>
      (mul_le_mul_of_nonneg_left (h t ht) hn).trans ?_⟩ <;>
    change _ ≤ G + H + N + N*H <;> linarith [mul_nonneg hn hH]

variable (data : PrepBounds f δ a.Y prep B₁ O B K)

include data in
theorem frozen_packet (path : SlotPath dom a b ρ e)
    (tube : Tube f A E δ) (he : fullTrace f a.θ ψ = Calibration.wall g)
    (hw : Calibration.Windows L ℓ B₁ (f.flux (-a.Y)) u g)
    (hT : T ∈ Ioc (0:ℝ) 1) (hf : ℓ < δ) (hl : ℓ ≤ T^2) (hr : ρ = T^6*ℓ)
    (hd : |d| ≤ max 1 O) :
    Calibration.Packet f A E δ (-a.Y) prep B K T ℓ ρ e u (frozen d g) (d • path.W) := by
  have hs := frozen_windows hw (le_max_left _ _) hd
  refine ⟨tube,a.field.smooth.neg,data.geom,CollarWave.windows_mono hs data.scales,
    data.bound,?_,data.decay,data.decay_nn,hT,hf,hl,hr,path.scaled_flow d,?_⟩
  · intro s t ht
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hs.wall_bound s) (abs_nonneg _)).trans (data.product _ ht)
  intro t ht s
  rw [Pi.smul_apply,Pi.smul_apply,path.boundary t ht s,he,frozen_wall,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul]
  ring

end SingleControl.Signed
