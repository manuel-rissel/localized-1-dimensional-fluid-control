module

public import SingleControl.PulseSlotLift
public import SingleControl.ConeHeatBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform local balances from the scalar solver and classical packets
-/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open Planar.WallData (read read_ae)
open SlotEnergy

set_option maxHeartbeats 1150000

variable {Γ A : Set Plane} {L : ℝ} {f : Frame L}
  {c : Arcs (interior A) Γ} {p : Densities c} {φ : ℝ → ℝ}
  {h : Domain (interior A) Γ} {a : Setup f c p φ}
  {A₀ B C N X₀ T Δ : ℝ} {α : ℝ → ℝ} {F G P : ℝ → H (interior A)}
  {x : X (interior A)} {W : ℝ → Scalar (interior A)}
  {ι : Type*} [Fintype ι] {S : ι → Slot}

theorem Setup.smooth_lift (a : Setup f c p φ) (h : Domain (interior A) Γ) :
    ∃ B, SmoothLift (a.value h) (a.diff h) B := by
  obtain ⟨U,hu⟩ := h.bounded.isCompact_closure.exists_bound_of_continuousOn
    a.smooth.continuous.continuousOn
  obtain ⟨D,hd⟩ := h.bounded.isCompact_closure.exists_bound_of_continuousOn
    (smooth_gradient a.smooth).continuous.continuousOn
  have hs : ⇑(a.value h) =ᵐ[volume.restrict (interior A)] a.ζ := read_ae _ _
  have hg : ⇑(a.diff h) =ᵐ[volume.restrict (interior A)] gradient a.ζ := read_ae _ _
  refine ⟨max 0 (max U D),le_max_left _ _,?_,?_,a.ζ,a.smooth,hs,hg⟩
  · filter_upwards [hs,ae_restrict_mem h.isOpen.measurableSet] with y he hy
    rw [he]
    exact (hu _ (subset_closure hy)).trans (le_max_of_le_right (le_max_left _ _))
  · filter_upwards [hg,ae_restrict_mem h.isOpen.measurableSet] with y he hy
    rw [he]
    exact (hd _ (subset_closure hy)).trans (le_max_of_le_right (le_max_right _ _))

theorem Setup.wind (a : Setup f c p φ) : Wind a.Y₀ := by
  refine ⟨a.M,a.field.multiplier,?_⟩
  intro u
  filter_upwards [a.represents,a.field.acts u] with y hy hu
  rw [hy,hu]

theorem Motion.material (u : Motion h a T x F (α + train S) W G P)
    (hp : Packed T Δ S) (b : ∀ i, Packet h a (S i))
    (hy : ∀ᵐ t ∂time T, ∀ᵐ y ∂volume.restrict (interior A),
      ‖(α t • a.Y₀ : H (interior A)) y‖ ≤ N)
    (hs : ContDiff ℝ (⊤ : ℕ∞) α) (hα : ∀ t ∈ Icc 0 T, |α t| ≤ A₀)
    (hα' : ∀ t ∈ Icc 0 T, |deriv α t| ≤ A₀) (hb : SmoothLift (a.value h) (a.diff h) B)
    (hf : MemLp F 2 (time T)) :
    Material h S T A₀ B N W (fun i => (b i).Q) a.Y₀ α F G P
      (fun i => (b i).D) (a.value h) (a.diff h) :=
  ⟨u.balance b,a.wind,hy,hs,hα,hα',hb,u.reduced_graph hp b,u.diff,hf⟩

end SingleControl.Cone.Passive
