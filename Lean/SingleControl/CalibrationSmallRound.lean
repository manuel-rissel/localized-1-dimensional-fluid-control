module
public import SingleControl.CalibrationRefund
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Admissible angles for the compensated wall input -/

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
    {tube : Tube f A E δ} {v₀ : Setup f c p p.u}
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

variable [CompactSpace K₃] [T2Space K₃] [CompactSpace P] [T2Space P]
  {I₀ J₀ : Set ℝ} {r : Lp ℝ 2 (time S)}

def angleRate (α gain T : ℝ) := (α+1)*T*gain

def angleCost (a₀ b₁ α gain : ℝ) (b : ℝ → ℝ) (T : ℝ) :=
  Clock.netCost a₀ b₁ (angleRate α gain T) (T^6*gain) b

def meanShift (gain : ℝ) (b : ℝ → ℝ) (T : ℝ) := -(T^6*gain)*Pulse.mass b

theorem mean_zero (gain : ℝ) (b : ℝ → ℝ) :
    Tendsto (meanShift gain b) (𝓝[>] 0) (𝓝 0) := by
  have he : Tendsto (fun T : ℝ => T) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  unfold meanShift
  simpa using (((he.pow 6).mul_const gain).neg.mul_const (Pulse.mass b))

theorem angle_sequence (hη : 0 < η₀) (a₀ b₁ α gain : ℝ) (b : ℝ → ℝ)
    {P : ℝ → Prop} (hp : ∀ᶠ T in 𝓝[>] 0, P T) :
    ∃ θ : ℕ → ℝ, Tendsto θ atTop (𝓝[>] 0) ∧ ∀ n, 0 < θ n ∧
      |angleCost a₀ b₁ α gain b (θ n)| ≤ 1 ∧ 2*angleCost a₀ b₁ α gain b (θ n) < η₀/2 ∧ P (θ n) := by
  have hh : Tendsto (angleCost a₀ b₁ α gain b) (𝓝[>] 0) (𝓝 0) := grid_cost a₀ b₁ α gain b
  have hc := hh.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))
  have hd := (hh.const_mul 2).eventually (gt_mem_nhds (show 2*(0:ℝ) < η₀/2 by
    rw [mul_zero]; exact half_pos hη))
  obtain ⟨_,θ,ht,hv⟩ := Signed.mesh_choice (P := fun _ T => |angleCost a₀ b₁ α gain b T| < 1 ∧
    2*angleCost a₀ b₁ α gain b T < η₀/2 ∧ P T) zero_lt_one (by
      filter_upwards [hp,hc,hd] with T hT h₁ h₂
      exact fun _ _ => ⟨h₁,h₂,hT⟩)
  exact ⟨θ,ht,fun n => ⟨(hv n).2.1,(hv n).2.2.1.le,(hv n).2.2.2⟩⟩

theorem Clocked.round (clocked : Clocked)
    (plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O)
    (hψ : SingleControl.Inlet.Trace c (copies dom B₀ F j u ψ))
    (hy : ⇑y =ᵐ[Cone.Inlet.ds c] copies dom B₀ F j u ψ)
    (hS : 0 < S) (hη : 0 < η₀) (hε : 0 < ε)
    (X : C(K₃,Solenoidal (interior A))) (F₀ : C(K₃,Reset.Drive (interior A) S))
    (hA : Cone.Background S S I₀ α₀) (hD : Cone.Background S S J₀ β₀)
    (hc : Continuous (fun x : P × ℝ => β₀ x.1 x.2)) (ho : 1 ≤ O)
    (hO : ∀ y, ∀ t ∈ Icc 0 S, |β₀ y t| ≤ O)
    (ha : 0 < a₀) (h₀ : a₀ < b₁) (hb : b₁ < s) (hs : s < S)
    (hsup : I₀ ∪ J₀ ⊆ Ioo a₀ b₁)
    (hU : ∀ k, ⇑(U₀ k) =ᵐ[time S] α₀ k)
    (hR : ∀ k, ⇑(R₀ k) =ᵐ[time S] β₀ k) (hr : ⇑r =ᵐ[time S] Clock.refund a₀)
    (hT : 0 < T) (hd₀ : 0 ≤ D)
    (hc₀ : 2 * angleCost a₀ b₁ α gain b T < η₀/2)
    (hB : ∀ k, Channel v₀.Y₀ (α₀ k + angleCost a₀ b₁ α gain b T • Clock.refund a₀)
      (U₀ k + angleCost a₀ b₁ α gain b T • r) (D₀ k) C)
    (hM : ∀ w : Scalar (interior A), ⇑(M₀ w) =ᵐ[volume.restrict (interior A)]
      fun x => w x • vector (CollarWave.drift dom m α b₀ T gain x))
    (hd : ∀ᶠ h : ℝ in 𝓝[>] 0,
      Nonempty (GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D h)) :
    Nonempty (Round tube dom l₀ a₀ b₁ s (meanShift gain b T) X F₀ v₀.q y v₀.Y₀ p.u α₀ β₀
      (fun k => U₀ k + angleCost a₀ b₁ α gain b T • r) R₀ G₀ Z D₀ M₀ v₀.M η₀ ε
      (correctionConstant gain M B J lo hi * T * √L)) := by
  let d := angleCost a₀ b₁ α gain b T
  have hr' := fun k => shift_ae (hU k) hr d
  have hsup' := union_subset_iff.mp hsup
  have hs₀ : ∀ k, tsupport (α₀ k) ⊆ Ioo a₀ b₁ := fun k => (hA.common k).trans hsup'.1
  have hs₁ : ∀ k, tsupport (β₀ k) ⊆ Ioo a₀ b₁ := fun k => (hD.common k).trans hsup'.2
  have hv : Varies α₀ U₀ := fun u v hu => full_limit (hU v) (fun n => hU (u n)) hu
  obtain ⟨κ,C₀,C₁,C₂,R₁,R₂,err,hl,hr₂,he,hp⟩ := clocked (W := W) (G := G)
    plan l₀ hS hη hε X F₀ α₀ β₀ hA hD hc ho hO ha h₀ hb hs hsup hT hd₀ hc₀
    (fun k => U₀ k + d • r) hr'
  exact round_exists plan hψ hy hT ha h₀ hb hs (shifted_varies hv r d) hB
    (fun k => shift_off ha h₀ hb (hs₀ k) d) (fun k => (hD.valid k).smooth.continuous)
    (fun k => amplitude_window (hR k) (hs₁ k)) hM hd hl hr₂ he hp

end SingleControl.Calibration
