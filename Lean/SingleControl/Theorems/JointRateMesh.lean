module
public import SingleControl.Theorems.JointLimitTracks
public import SingleControl.CalibrationTracks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform mesh selection for a finite list at fixed angle -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

variable {ι : Type} [Fintype ι]
variable {A Γ E : Set Plane} {L K δ s T a b μ C H₀ : ℝ} {f : Frame L} {c : Arcs (interior A) Γ}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {B D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {e : Wall L} {y : Cone.Rough.BoundaryData c} {z : ι → Cone.Rough.BoundaryData c}
  {u r : Lp ℝ 2 (time T)} {Y : H (interior A)} {α β : ℝ → ℝ}
  {M N : Scalar (interior A) →L[ℝ] H (interior A)}

variable {K₀ P : Type} [TopologicalSpace K₀] [TopologicalSpace P]
  [CompactSpace K₀] [CompactSpace P]
  {X : C(K₀,Solenoidal (interior A))} {J : C(K₀,Reset.Drive (interior A) T)}
  {α₀ : P → ℝ → ℝ} {β₀ : ι → P → ℝ → ℝ} {φ : ℝ → ℝ} {η ε : ℝ}
  {G : C(P,Signals c T)} {Z : C(K₀ × P,Scalar (interior A))}
  {U : P → Lp ℝ 2 (time T)} {R : P → ι → Lp ℝ 2 (time T)} {I₀ J₀ : Set ℝ}
  {B₁ : P → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}

/-- If every subsequential limit has error at most C, each strictly
larger tolerance works for the whole family beyond one mesh index. -/
theorem SlotRound.accurate {bound d : ℝ}
    (q : SlotRound tube dom l a b s μ X J y z Y φ α₀ β₀ U R B₁ M N η ε bound)
    (ha : Cone.Background T T I₀ α₀) (hb : ∀ i, Continuous (fun z : P × ℝ => β₀ i z.1 z.2))
    (h : ∀ v, ‖(q.solution v).endValue - Z v‖ ≤ C) (hd : C < d) :
    ∀ᶠ n in atTop, ∀ k, ‖q.kicked n k - Z k‖ < d := by
  by_contra hbad
  have hb' (m : ℕ) : ∃ n ≥ m, ∃ k, d ≤ ‖q.kicked n k - Z k‖ := by
    by_contra! hn
    exact hbad (eventually_atTop.mpr ⟨m,hn⟩)
  choose p hp k hk using hb'
  obtain ⟨v,σ,hσ,hv⟩ := ((list_tracks ha hb X J a b).and (Tracks.image Z.continuous)).subseq k
  have ht := q.limit (p ∘ σ) ((tendsto_atTop_mono hp tendsto_id).comp hσ.tendsto_atTop) _ v hv.1
  have hc := (ht.sub hv.2).norm
  obtain ⟨n,hn⟩ := (hc.eventually (gt_mem_nhds ((h v).trans_lt hd))).exists
  exact (hk (σ n)).not_gt hn

/-- A half-tolerance in the limit suffices for actual physical controls,
including exact compensation of the accumulated primitive. -/
theorem SlotRound.of_half_error {bound : ℝ}
    (q : SlotRound tube dom l a b s μ X J y z Y φ α₀ β₀ U R B₁ M N η ε bound)
    (ha : Cone.Background T T I₀ α₀) (hb : ∀ i, Continuous (fun z : P × ℝ => β₀ i z.1 z.2))
    (hε : 0 < ε) (h : ∀ v, ‖(q.solution v).endValue - Z v‖ ≤ ε/2)
    (ht : ∀ k u z', JointWall.Reads dom Y (X k) (J k) (α₀ u) (G u) z' → z' = Z (k,u)) :
    ∃ B, JointWall.Realizes dom Y φ X J α₀ G B η ε := by
  obtain ⟨n,hn⟩ := (q.accurate ha hb h (d := 2*ε/3) (by linarith)).exists
  refine (q.trial n).realizes (d := 2*ε/3) ?_ (by linarith)
  intro k u z' hz
  rw [ht k u z' hz]
  exact hn (k,u)

end SingleControl.Calibration
