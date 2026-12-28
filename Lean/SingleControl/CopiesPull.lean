module
public import SingleControl.MarginOrigins
public import SingleControl.LastCutUnique

/-! # Realization of the negative half-cycle by the physical scalar control -/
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

variable {m : @HarmonicLifts p.gates _ _ D} (j : @TraceLifts p.gates _ _ D m)

theorem copies_pull (hY : ProfileLift p Y) (hφ : SingleControl.Inlet.Trace c φ)
    (hD : c.Aligned D) (h : ConeRealization dom p Y φ) (hσ : 0 < σ) :
    CopiesLeg dom c Y φ (@pullRun _ _ p.gates D m j 1 σ) (-σ) (σ+σ) := by
  let pa : GatePair := p.gates
  intro T a d ha hd ht K _ _ _ X F
  obtain ⟨f,hf⟩ := joint_drive ha hd.le ht F
  obtain ⟨V,hV⟩ := family_evolution j hd X hf
    (density_pull.regular hd continuous_id a (-σ)) (regular_zero _)
  refine copies_of_margins hd V (fun k => pull_origin j hd (hV _ k)) ?_
  intro r hr ε hε
  let α := padded Profiles.ρ (-σ) d r
  let Z : C(K,Scalar Ω) := V.curry r
  refine realize_pull h hY hφ ha hd hσ hε hf hr (Z := Z) ?_
  intro k
  obtain ⟨s,hs,he⟩ := hV r k
  obtain ⟨M,⟨l⟩⟩ := dom.velocity_interpolation
  have hc : Continuous (JointWall.delay a α) :=
    (density_pull.smooth_pad _ _).continuous.comp (continuous_id.sub continuous_const)
  obtain ⟨u,hu⟩ := Cut.zero_segment dom hY hD j hc s hs hd
    (force_interval ha ht (F k)) l (hf k)
  have hbg : (fun t => JointWall.delay a α (a+t) • Y) = fun t => α t • Y := by
    funext t
    rw [JointWall.delay,add_sub_cancel_left]
  rw [hbg] at hu
  refine ⟨M,l,u,(fun t => (Reset.recover dom (s.z (a+t))).val),?_,?_⟩
  · rw [map_zero]
    exact hu
  · change _ = (Reset.recover dom (V (r,k))).val
    rw [he]

end SingleControl.Reversal
