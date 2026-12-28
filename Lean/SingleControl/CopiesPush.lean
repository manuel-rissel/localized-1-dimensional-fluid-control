module
public import SingleControl.MarginRead

/-! # Realization of the positive half-cycle by an available extra trace -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {G J : RunLeg Ω}
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

variable {D : Chart Ω (frontier Ω)} {f : C(K,Drive Ω d)}

variable {q : ℝ → ℝ} (hψ : SingleControl.Inlet.Trace c (φ+q))
    (hn : ∃ y, (φ+q) y ≠ 0) {m : @HarmonicLifts (Wall.pair p hψ hn) _ _ D}
    (j : @TraceLifts (Wall.pair p hψ hn) _ _ D m)

theorem copies_push (hY : ProfileLift p Y) (hφ : SingleControl.Inlet.Trace c φ)
    (hD : c.Aligned D) (h : JointWall.Available dom c Y φ q) (hσ : 0 < σ) :
    CopiesLeg dom c Y φ (@pushRun _ _ (Wall.pair p hψ hn) D m j 1 (2/3) σ) σ (σ+σ) := by
  let pa : GatePair := Wall.pair p hψ hn
  intro T a d ha hd ht K _ _ _ X F
  obtain ⟨f,hf⟩ := joint_drive ha hd.le ht F
  obtain ⟨V,hV⟩ := family_evolution j hd X hf (regular_zero _)
    (density_push.regular hd continuous_id a σ).scale
  refine copies_of_margins hd V (fun k => push_origin j hd (hV _ k)) ?_
  intro r hr ε hε
  have hc := density_push.control σ hd hr
  obtain ⟨g,hg⟩ := joint_trace hψ hc.smooth.continuous d
  refine realize_push h hY hφ ha hd hσ hε hf hr hg (Z := V.curry r) ?_
  intro k
  obtain ⟨s,hs,he⟩ := hV r k
  rw [hY.unique (profile_lift p hψ hn hD j) dom]
  exact push_reads dom hD hψ rfl hd hc (force_interval ha ht (F k)) (hf k) hg s hs he

end SingleControl.Reversal
