module
public import SingleControl.CalibrationRoundExists
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Eliminating the angle, the residual drift, and the wall error -/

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

variable {K₀ P : Type} [TopologicalSpace K₀] [TopologicalSpace P]
  {X : C(K₀,Solenoidal (interior A))} {J : C(K₀,Reset.Drive (interior A) T)}
  {α₀ β₀ : P → ℝ → ℝ} {φ ψ : ℝ → ℝ} {η ε : ℝ}
  {G : C(P,Signals c T)} {Z : C(K₀ × P,Scalar (interior A))}
  {U R : P → Lp ℝ 2 (time T)}
  {h γ κ C₀ C₁ C₂ R₁ R₂ err : ℝ} {m : ℕ} {p : Fin m → Slot}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)} {v : Scalar (interior A)}

variable {α₁ : P → ℝ → ℝ} {B₁ : P → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}

variable {U₁ : ℕ → P → Lp ℝ 2 (time T)} {d θ μ' : ℕ → ℝ}
  {B' : ℕ → P → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T} {M' : ℕ → Scalar (interior A) →L[ℝ] H (interior A)}
  {α' : ℕ → P → ℝ → ℝ} {C' W₀ W₁ : ℝ}

omit [TopologicalSpace P] in
theorem shifted_varies (hu : Varies α₀ U) (r : Lp ℝ 2 (time T)) (d : ℝ) :
    Varies α₀ (fun k => U k + d • r) :=
  fun u v hv => (hu u v hv).add tendsto_const_nhds

theorem two_limits
    (hY : ∀ᵐ x ∂volume.restrict (interior A), ‖Y x‖ ≤ H₀)
    (hs : 0 < s) (hT : s < T)
    (hD : ∀ k, Channel Y (α₀ k) (U k) (B₁ k) C)
    (hR : ∀ k, ⇑(R k) =ᵐ[time T] β₀ k)
    (hb : ∀ k, tsupport (β₀ k) ⊆ Ioo a b)
    (hg : ∀ k, G k = scaled y (U k) + scaled z (R k))
    (hi : ∀ k, JointWall.Idle s (α₀ k) (G k))
    (hz : ∀ k v, JointWall.Reads dom Y (X k) (J k) (α₀ v) (G v) (Z (k,v)))
    (hθ : Tendsto θ atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0))
    (hμ : Tendsto μ' atTop (𝓝 0)) (hm : ∀ n, ‖M' n‖ ≤ W₁ * θ n)
    (hD' : ∀ n k, Channel Y (α' n k) (U k + d n • r) (B' n k) C')
    (q : ∀ n, Round tube dom l a b s (μ' n) X J y z Y φ α₀ β₀
      (fun k => U k + d n • r) R G Z (B' n) (M' n) N η ε (W₀ * θ n * √L)) :
    TwoLimits dom Y φ X J α₀ β₀ G Z a b η ε := by
  have hu : Varies α₀ U :=
    fun u v hv => full_limit (hD v).value (fun i => (hD (u i)).value) hv
  have hr (u : ℕ → K₀ × P) (v : K₀ × P) (h : Along X J α₀ β₀ G Z a b u v) :
      Tendsto (fun n => R (u n).2) atTop (𝓝 (R v.2)) :=
    local_limit (hR _) (fun n => hR _) (hb _) (fun _ => hb _) h.scalar
  refine ⟨fun n u => ((q n).solution u).endValue,fun n => (q n).kicked,?_,?_⟩
  · intro p hp u v hv
    have hh := (hu (fun n => (u n).2) v.2 hv.drift).add ((hd.comp hp).smul_const r)
    rw [zero_smul,add_zero] at hh
    exact answer_target (fun n => (q (p n)).solution (u n)) hs hT hY (hD v.2)
      (fun n => hD' (p n) (u n).2) (fun n => (q (p n)).transport) hv.start hv.drive hh
      (hr u v hv) (hg v.2) (hi v.2) (hz v.1 v.2)
      (angles_zero (hθ.comp hp) (fun n => (q (p n)).size))
      (motions_zero (hθ.comp hp) (fun n => hm (p n)) (hμ.comp hp) N)
  refine Eventually.of_forall fun j => ⟨Eventually.of_forall (q j).trial,?_⟩
  intro p hp u v hv
  exact ⟨(q j).limit p hp u v hv,answer_continuous ((q j).solution v)
    (fun n => (q j).solution (u n)) hs hT hY (hD' j v.2) (fun n => hD' j (u n).2)
    (q j).transport hv.start hv.drive (shifted_varies hu r (d j) (fun n => (u n).2) v.2 hv.drift)
    (hr u v hv)⟩

end SingleControl.Calibration
