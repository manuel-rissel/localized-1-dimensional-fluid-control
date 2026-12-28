module
public import SingleControl.MeshRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The lifted energy slice for an actual pre-jump trajectory -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
open SingleControl.Pulse.Cartesian hiding recover
open scoped InnerProductSpace
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Passive (pairing)
open SingleControl.Calibration (signedDrift)
variable {E Γ : Set Plane} {dom : Domain (interior E) Γ}
  {c : Arcs (interior E) Γ} {p : Densities c} {Y : H (interior E)}
  {Q : Scalar (interior E) →L[ℝ] Scalar (interior E)}
  {n : ℕ} {σ : Fin n → Pulse.Slot} {T Δ γ h C κ R : ℝ}
  {α A₀ : ℝ → ℝ} {g g₀ : Signals c T} {q₀ q₁ : Cone.Rough.BoundaryData c}
  {b₁ b₂ : Fin n → ℝ → ℝ}
  {D₁ : Fin n → ℝ → Scalar (interior E)} {L₁ : Fin n → ℝ → H (interior E)}
  {f : Drive (interior E) T} {x : Solenoidal (interior E)}
  {q : Scalar (interior E)} {l : VelocityInterpolation (interior E) R}
  {r : Fin n → Scalar (interior E)} {U : ℝ → H (interior E)}
  {u : ℝ → X (interior E)} {S : Fin n → ℝ}
  {M N : ℝ → Scalar (interior E) →L[ℝ] H (interior E)}
  {P : V (interior E) T →L[ℝ] Load (interior E) T}

open Planar.WallData (read)
variable {ζ₀ ζ₁ : Plane → ℝ} {A B X : ℝ}
  {h₀ : ContDiff ℝ ∞ ζ₀} {h₁ : ContDiff ℝ ∞ ζ₁}
variable {m : Material dom c Y T Δ γ h C σ α A₀ g g₀ q₁ b₁ b₂ D₁ L₁}
  (op : PassageBounds dom Q σ D₁ h C)
  (a : Regular m q₀ h₀ h₁ A B X)

include m in
theorem Material.agrees {i : Fin n} {s : ℝ} {W : ℝ → Scalar (interior E)}
    (hp : Prior σ i s (γ*h))
    (hw : ∀ t ∈ Ico s (σ i).stop, vorticity (interior E) U t = W (t-s)) :
    EqOn (pre (σ i) (D₁ i) (fun t => W (t-s)))
      (remainder σ D₁ (vorticity (interior E) U))
      (Ioo (origin (σ i) (γ*h)) (σ i).stop) := by
  intro t ht
  have hi := Isolated.of_schedule m.schedule i
  have he := hi.agrees (R := fun j => signedDrift (b₂ j) Y (D₁ j) - L₁ j)
    m.packed (m.passive i) (vorticity (interior E) U) ht
  rw [← he,pre,pre,Pi.sub_apply,Pi.sub_apply,hw t ⟨hp.room.trans ht.1.le,ht.2⟩]

include a in
theorem Regular.slice (hY : ProfileLift p Y) (i : Fin n)
    (hf : (∫ t in Icc 0 T, ‖f t‖^2) ≤ X)
    (hb : Before dom Y 0 x f α g Q (ends σ) r U i) :
    Nonempty (Slice dom (σ i) (γ*h)
      (Energy.budget dom (read dom h₀.continuous) Y (read dom (smooth_gradient h₀).continuous) A B C T X)
      (remainder σ D₁ (vorticity (interior E) U)) (D₁ i) (fun t => A₀ t • Y)) := by
  obtain ⟨s,z',W,G,P,hp,hW,_,hw⟩ := hb.rough_motion m.schedule a.order hY a.normal
    (a.first i) a.smooth (a.pulse i) h₀ h₁ a.wall₀ a.wall₁ (a.on_pair i)
  obtain ⟨w,hd⟩ := m.path i
  have hg := (mul_pos m.schedule.gap m.schedule.step).le
  have he : ∀ t ∈ Icc s (σ i).stop, α t = A₀ t + b₂ i t :=
    fun t ht => (m.split t).trans (congrArg (A₀ t + ·) (hp.sum_eq m.stream ht))
  have hm := Energy.of_motion hW hg hp.room he
  have hs := (slot_in_time m.packed i (right_mem_Icc.mpr (sub_le_self _ (sq_nonneg _)))).2
  exact Energy.Data.slice ⟨hm,hg,(a.first i).le,hs,(m.radius i).trans m.step,m.nn,a.nonneg,hd,
    m.passive i,a.square i,a.graph i,m.wall i,m.stream i,m.pulse i,
    m.agrees hp hw,a.wind,a.lift,a.smooth,a.amplitude,m.drift,Lp.memLp f,
    (m.budget i).trans (m.step.trans a.one),a.variation i,hf⟩

end SingleControl.Mesh
