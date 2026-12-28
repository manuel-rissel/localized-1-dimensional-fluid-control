module
public import SingleControl.Theorems.SmoothingPhysical
public import SingleControl.Theorems.AngleBall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From an effective packet to a physical family at a fixed angle -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

variable {A Γ E : Set Plane} {L K δ s T a b μ C H₀ : ℝ} {f : Frame L} {c : Arcs (interior A) Γ}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {B D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {e : Wall L} {y z : Cone.Rough.BoundaryData c}
  {u r : Lp ℝ 2 (time T)} {Y : H (interior A)} {α β : ℝ → ℝ}
  {M N : Scalar (interior A) →L[ℝ] H (interior A)}

variable {K₀ P : Type} [TopologicalSpace K₀] [TopologicalSpace P]
  [CompactSpace K₀] [CompactSpace P]
  {X : C(K₀,Solenoidal (interior A))} {J : C(K₀,Reset.Drive (interior A) T)}
  {α₀ β₀ : P → ℝ → ℝ} {φ : ℝ → ℝ} {η ε : ℝ}
  {G : C(P,Signals c T)} {Z : C(K₀ × P,Scalar (interior A))}
  {U R : P → Lp ℝ 2 (time T)} {I₀ J₀ : Set ℝ}
  {B₁ : P → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}

open SingleControl.Cone.Passive
variable {p : Densities c} {I : SignedRealization.Law p} {F : Finset (SignedRealization.Probe I)}
  {A₀ : ℝ}

/-- The constant is uniform on the compact family, before the angle, the
choice of multiplier and the realization of the limiting round. -/
theorem packet_family_error
    (tube : Tube f A E δ) (dom : Domain (interior A) Γ) (l : VelocityInterpolation (interior A) K)
    (g : Setup f c p I.φ) (m : Cut.OutwardLift p g.Y₀)
    (hs : 0 ≤ s) (hT : s < T)
    (a b κ : ℝ) (β : ↥F → ℝ) (b₀ : ℝ → ℝ)
    (ρ : Lp ℝ 2 (time T)) (W₀ : ℝ) (hA : 0 < A₀)
    (ha : Cone.Background T T I₀ α₀) (hb : Cone.Background T T J₀ β₀)
    (hu : ∀ k, ⇑(U k) =ᵐ[time T] α₀ k) (hr : ∀ k, ⇑(R k) =ᵐ[time T] β₀ k)
    (hD : ∀ k, Channel g.Y₀ (α₀ k) (U k) (B₁ k) C)
    (hg : ∀ k, G k = scaled g.q (U k) + scaled z (R k))
    (hi : ∀ k, JointWall.Idle s (α₀ k) (G k))
    (hz : ∀ k v, JointWall.Reads dom g.Y₀ (X k) (J k) (α₀ v) (G v) (Z (k,v))) :
    ∃ C₀ ≥ 0, ∀ {θ C' η ε : ℝ}
      {M : Scalar (interior A) →L[ℝ] H (interior A)}
      {B' : P → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T},
      let d := angleCost a b κ A₀ b₀ θ
      θ ∈ Icc (0:ℝ) 1 → A₀*θ ≤ 1 →
      (∀ k, Channel g.Y₀ (α₀ k + d • Clock.refund a) (U k + d • ρ) (B' k) C') →
      (∀ v : Scalar (interior A), ⇑(M v) =ᵐ[volume.restrict (interior A)]
        fun t => v t • vector (SignedRealization.drift dom m κ β θ A₀ t)) →
      ∀ q : Round tube dom l a b s (meanShift A₀ b₀ θ) X J g.q z g.Y₀ I.φ α₀ β₀
        (fun k => U k + d • ρ) R G Z B' M g.M η ε (W₀ * θ * √L),
        ∀ v, ‖(q.solution v).endValue - Z v‖ ≤ C₀ * (A₀*θ) := by
  refine (packet_ball X J ha hb hu hr).elim ?_
  intro D hD'
  refine (uniform_compensated tube dom l z g m hs hT a b κ β b₀ ρ W₀ hA hD'.1).elim ?_
  intro X₀ hx
  refine hx.2.elim ?_
  intro C₀ hc
  refine ⟨C₀,hc.1,?_⟩
  intro θ C' η ε M B' d hθ hη h' hm q v
  have hv := hD'.2 v.1 v.2
  have hi' := hi v.2
  have hz' := hz v.1 v.2
  rw [hg] at hi' hz'
  refine (hc.2 hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 (ha.valid v.2).smooth.continuous
    hv.2.2.2.2 (hD v.2) hi' hz').elim ?_
  intro w hw
  refine hw.elim ?_
  intro W hW
  refine hW.elim ?_
  intro p₀ hp
  refine (hp.2 hθ hη q.size (h' v.2) q.transport hm (q.solution v)).elim ?_
  intro p' hp'
  have h := hp'.2.2.2.2
  rw [hp.1] at h
  exact h

end SingleControl.Calibration
