module
public import SingleControl.Theorems.JointLimitLimits
public import SingleControl.Theorems.JointLimitTarget

/-! # Joint nonlinear convergence, first in the mesh and then in the angle -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace


open Planar.ArcControl

variable {A Γ E : Set Plane} {L K δ s T a b μ C H₀ : ℝ} {f : Frame L} {c : Arcs (interior A) Γ}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {B D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {y : Cone.Rough.BoundaryData c}
  {u : Lp ℝ 2 (time T)} {Y : H (interior A)} {α : ℝ → ℝ}
  {M N : Scalar (interior A) →L[ℝ] H (interior A)}

variable {ι : Type} [Fintype ι] {z : ι → Cone.Rough.BoundaryData c} {e : ι → Wall L}
  {r : ι → Lp ℝ 2 (time T)} {β : ι → ℝ → ℝ}

variable {K₀ P : Type} [TopologicalSpace K₀] [TopologicalSpace P]
  {X₀ : C(K₀,Solenoidal (interior A))} {J : C(K₀,Reset.Drive (interior A) T)}
  {α₀ α₁ : P → ℝ → ℝ} {β₀ : ι → P → ℝ → ℝ} {φ : ℝ → ℝ} {η ε : ℝ}
  {G : C(P,Signals c T)} {Z : C(K₀ × P,Scalar (interior A))}
  {U : P → Lp ℝ 2 (time T)} {R : P → ι → Lp ℝ 2 (time T)}
  {B₁ : P → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {C' W₀ W₁ : ℝ}

variable {d θ μ' : ℕ → ℝ} {ρ : Lp ℝ 2 (time T)}
  {B' : ℕ → P → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {M' : ℕ → Scalar (interior A) →L[ℝ] H (interior A)}
  {α' : ℕ → P → ℝ → ℝ}

theorem list_limits
    (hY : ∀ᵐ x ∂volume.restrict (interior A), ‖Y x‖ ≤ H₀)
    (hs : 0 < s) (hT : s < T)
    (hD : ∀ k, Channel Y (α₀ k) (U k) (B₁ k) C)
    (hR : ∀ k i, ⇑(R k i) =ᵐ[time T] β₀ i k)
    (hb : ∀ k i, tsupport (β₀ i k) ⊆ Ioo a b)
    (hg : ∀ k, G k = scaled y (U k) + sumTrace z (R k))
    (hi : ∀ k, JointWall.Idle s (α₀ k) (G k))
    (hz : ∀ k v, JointWall.Reads dom Y (X₀ k) (J k) (α₀ v) (G v) (Z (k,v)))
    (hθ : Tendsto θ atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0))
    (hμ : Tendsto μ' atTop (𝓝 0)) (hm : ∀ n, ‖M' n‖ ≤ W₁ * θ n)
    (hD' : ∀ n k, Channel Y (α' n k) (U k + d n • ρ) (B' n k) C')
    (q : ∀ n, SlotRound tube dom l a b s (μ' n) X₀ J y z Y φ α₀ β₀
      (fun k => U k + d n • ρ) R (B' n) (M' n) N η ε (W₀ * θ n * √L)) :
    ListLimits c dom Y φ X₀ J α₀ β₀ Z a b η ε := by
  have hu : Varies α₀ U :=
    fun u v hv => full_limit (hD v).value (fun i => (hD (u i)).value) hv
  have hr (u : ℕ → K₀ × P) (v : K₀ × P) (h : AlongList X₀ J α₀ β₀ a b u v) :
      ∀ i, Tendsto (fun n => R (u n).2 i) atTop (𝓝 (R v.2 i)) :=
    fun i => local_limit (hR _ i) (fun n => hR _ i) (hb _ i) (fun _ => hb _ i) (h.scalar i)
  refine ⟨fun n u => ((q n).solution u).endValue,fun n => (q n).kicked,?_,?_⟩
  · intro p hp u v hv
    have hh := (hu (fun n => (u n).2) v.2 hv.drift).add ((hd.comp hp).smul_const ρ)
    rw [zero_smul,add_zero] at hh
    exact slot_target (fun n => (q (p n)).solution (u n)) hs hT hY (hD v.2)
      (fun n => hD' (p n) (u n).2) (fun n => (q (p n)).transport) hv.start hv.drive hh
      (hr u v hv) (hg v.2) (hi v.2) (hz v.1 v.2)
      (fun i => angles_zero (hθ.comp hp) (fun n => (q (p n)).size i))
      (motions_zero (hθ.comp hp) (fun n => hm (p n)) (hμ.comp hp) N)
  refine Eventually.of_forall fun j => ⟨Eventually.of_forall (q j).trial,?_⟩
  intro p hp u v hv
  exact ⟨(q j).limit p hp u v hv,slot_continuous ((q j).solution v)
    (fun n => (q j).solution (u n)) hs hT hY (hD' j v.2) (fun n => hD' j (u n).2)
    (q j).transport hv.start hv.drive (shifted_varies hu ρ (d j) (fun n => (u n).2) v.2 hv.drift)
    (hr u v hv)⟩

end SingleControl.Calibration
