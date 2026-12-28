module
public import SingleControl.CalibrationAnswerLimits
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Convergence from measured kicked trajectories -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1500000

open Planar.ArcControl

variable {A Γ : Set Plane} {K s T μ : ℝ} {c : Arcs (interior A) Γ}

open SingleControl.Pulse.Cartesian.Flux

section
variable {m : ℕ}

structure Measured (dom : Domain (interior A) Γ) (l : VelocityInterpolation (interior A) K)
    (s γ κ C₀ C₁ C₂ R₁ R₂ h μ : ℝ) (p : Fin m → Slot) (x : Solenoidal (interior A)) (j : Reset.Drive (interior A) T)
    (y : Cone.Rough.BoundaryData c) (Y : H (interior A)) (u : Lp ℝ 2 (time T)) (α β : ℝ → ℝ)
    (B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T) (Q : Scalar (interior A) →L[ℝ] Scalar (interior A)) (v z₀ : Scalar (interior A)) where
  Δ : ℝ
  cut : Cut dom T Δ γ h κ C₀ p l (Cone.Rough.wallLoad dom 1 j (scaled y u)) B
  channel : Channel Y α u B C₂
  prior : Mesh.PriorValues cut
  start : cut.U 0 = x.val
  velocity : cut.V = Y
  moved : ∀ i, cut.moved i = Q (cut.old i)
  pulse : ∀ i, cut.incoming i = β (p i).stop • v
  mass : ∀ i, (∫ r in times (p i).stop (p i).r, cut.σ i r) = μ*h
  small : C₁*h ≤ 1
  le : C₀ ≤ C₁
  control : cut.Control C₁
  bounded : (Cut.grid control le small).Controlled R₁ R₂
  final : FinalBalance l s j cut.jet (Cut.grid control le small).U
  value : Mesh.vorticity (interior A) (Cut.grid control le small).U T = z₀

end

variable {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {y : Cone.Rough.BoundaryData c} {u : Lp ℝ 2 (time T)} {Y : H (interior A)} {α β : ℝ → ℝ}
  {m : ℕ} {p : Fin m → Slot} {h γ κ Δ C₀ C₁ C₂ R₁ R₂ : ℝ}
  {v z₀ : Scalar (interior A)} {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)}

theorem measure_cut {b₂ : Fin m → ℝ → ℝ} {D₁ : Fin m → ℝ → Scalar (interior A)}
    {g : Cut dom T Δ γ h κ C₀ p l (Cone.Rough.wallLoad dom 1 j (scaled y u)) B}
    (hm : Mesh.Matches g x z₀ Y α Q b₂ D₁) (hp : Mesh.PriorValues g)
    (hc : Channel Y α u B C₂) (hs : 0 ≤ s) (ht : ∀ i, (p i).stop ≤ s)
    (ha : ∀ t, s ≤ t → α t = 0)
    (hi : ∀ i, Mesh.packet p Q D₁ i = β (p i).stop • v)
    (hmass : ∀ i, (∫ r in times (p i).stop (p i).r, b₂ i r) = μ*h)
    (hj : C₁*h ≤ 1) (hl : C₀ ≤ C₁) (hg : g.Control C₁)
    (hb : (Cut.grid hg hl hj).Controlled R₁ R₂) :
    Nonempty (Measured dom l s γ κ C₀ C₁ C₂ R₁ R₂ h μ p x j y Y u α β B Q v z₀) := by
  have hid : JointWall.Idle s α (scaled y u) := by
    have hsub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset hsub (scaled_eq y u),
      ae_restrict_of_ae_restrict_of_subset hsub hc.value] with t ht he hv
    exact ⟨ha t ht.1,by rw [he,hv,ha t ht.1,zero_smul]⟩
  exact ⟨⟨Δ,g,hc,hp,hm.start,hm.velocity,congrFun hm.moved,
    fun i => (congrFun hm.incoming i).trans (hi i),fun i => by rw [hm.signals]; exact hmass i,
    hj,hl,hg,hb,hm.final hs ht (hid.mono fun _ h => h.1) (hid.mono fun _ h => h.2) hg hl hj,
    (hm.values hg hl hj).2⟩⟩

end SingleControl.Calibration
