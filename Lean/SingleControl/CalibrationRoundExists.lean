module
public import SingleControl.CalibrationRound
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # One common signed grid and its limit for every moving parameter -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1500000

open Planar.ArcControl


open Signed CollarWave Cone.Passive Separate MeasureTheory
open SingleControl.WavePacket SingleControl.WavePacket.Word
variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c} {Y : H (interior A)}
    {L δ θ t h u τ T M N α l Q gain lo hi B B₁ J O R D : ℝ}
    {K K₀ U I : Set ℝ} {φ b ψ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f A E δ} {v₀ : Setup f c p φ}
    {B₀ : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B₀ F U} {q : Window B₀ U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior A) E δ R}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ}

open SingleControl.WavePacket SingleControl.WavePacket.Word
variable {W G : List (Leg q.levels)} {η : ℕ → ℝ}
  {y : Cone.Rough.BoundaryData c}
  {plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O}


variable {a₀ b₁ : ℝ}


variable {K₃ P : Type} [TopologicalSpace K₃] [TopologicalSpace P]
  {S K₁ s μ γ κ C₀ C₁ C₂ R₁ R₂ η₀ ε : ℝ}
  {l₀ : VelocityInterpolation (interior A) K₁}
  {X : C(K₃,Solenoidal (interior A))} {F₀ : C(K₃,Reset.Drive (interior A) S)}
  {α₀ α₁ β₀ : P → ℝ → ℝ}
  {G₀ : C(P,Signals c S)} {Z : C(K₃ × P,Scalar (interior A))}
  {U₀ R₀ : P → Lp ℝ 2 (time S)}
  {M₀ : Scalar (interior A) →L[ℝ] H (interior A)}
  {D₀ : P → Cone.Rough.V (interior A) S →L[ℝ] Load (interior A) S}
  {C : ℝ} {err : ℝ → ℝ}

theorem round_exists
    (plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O)
    (hψ : SingleControl.Inlet.Trace c (copies dom B₀ F j u ψ))
    (hy : ⇑y =ᵐ[Cone.Inlet.ds c] copies dom B₀ F j u ψ)
    (hT : 0 < T) (ha : 0 < a₀) (h₀ : a₀ < b₁) (hb : b₁ < s) (hs : s < S)
    (hU : Varies α₀ U₀) (hD : ∀ k, Channel v₀.Y₀ (α₁ k) (U₀ k) (D₀ k) C)
    (hα : ∀ k t, s ≤ t → α₁ k t = 0)
    (hβ : ∀ k, Continuous (β₀ k))
    (hR : ∀ k, ⇑(R₀ k) =ᵐ[time S] (Ioc a₀ b₁).indicator (β₀ k))
    (hM : ∀ w : Scalar (interior A), ⇑(M₀ w) =ᵐ[volume.restrict (interior A)]
      fun x => w x • vector (CollarWave.drift dom m α b₀ T gain x))
    (hd : ∀ᶠ h : ℝ in 𝓝[>] 0,
      Nonempty (GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D h))
    (hl : 0 ≤ R₁) (hr : 0 ≤ R₂) (he : Tendsto err (𝓝[>] 0) (𝓝 0))
    (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : ℕ, (n:ℝ)*h = b₁-a₀ →
      ∀ g : GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D h,
      ∃ σ : Fin n → Slot, Clock.Timing S a₀ b₁ h ((T^6*gain)*h) σ ∧
        Nonempty (Attempt dom l₀ s γ κ C₀ C₁ C₂ R₁ R₂ h μ σ X F₀ v₀.q v₀.Y₀ φ α₀ β₀ U₀
          g.Q g.packet η₀ ε (err h))) :
    Nonempty (Round tube dom l₀ a₀ b₁ s μ X F₀ v₀.q y v₀.Y₀ φ α₀ β₀ U₀ R₀ G₀ Z D₀ M₀ v₀.M η₀ ε
      (correctionConstant gain M B J lo hi * T * √L)) := by
  obtain ⟨k,r,d,z,ht,hk,hz,hn⟩ := plan.sequence hψ hy hT h₀ hd _ hp
  choose σ hh using fun n => (hk n).2.2
  let tr := fun n => (hh n).2.some
  obtain ⟨D',hD'⟩ := window_exists S a₀ b₁ μ M₀ v₀.M
  have hs₀ : 0 < s := ha.trans (h₀.trans hb)

  let sol (u : K₃ × P) := (answer_exists tube dom l₀ (X u.1) (F₀ u.1) v₀.q y z
    hb hs₀ hs (hD u.2) hD' (hα u.2) (hR u.2)).some
  refine ⟨⟨z,hz,D',hD',sol,fun n => (tr n).Z,fun n => (tr n).trial,?_⟩⟩
  intro i hi τ' v hv
  have hh₁ := ht.comp hi
  have hu := approach (fun n => (tr (i n)).close (τ' n)) (he.comp hh₁)
    (hU (fun n => (τ' n).2) v.2 hv.drift)
  exact plan.answer_mesh (fun n => d (i n)) (sol v)
    (fun n => (tr (i n)).reading (τ' n)) hs₀ hs ha.le (hb.trans hs).le (hD v.2)
    (hR v.2) hM hD' (tendsto_nhdsWithin_iff.mp hh₁).1
    (fun n => by rw [(hk (i n)).1,add_sub_cancel]) (fun n => (hh (i n)).1.cell) hl hr
    (hn.subseq hi) (hβ v.2) hv.scalar hv.start hv.drive hu

end SingleControl.Calibration
