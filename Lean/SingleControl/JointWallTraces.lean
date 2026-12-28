module
public import SingleControl.JointWallHarmonic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Input representations and independence of the interpolation bound -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


open Planar.WallData (read read_ae)
variable {G : ℝ → H Ω} {z' : ℝ → Scalar Ω} {g : Signals c d}


variable {A : K → ℝ → ℝ} {f : Drive Ω d} {M C : ℝ} {l : VelocityInterpolation Ω C}


theorem switch {x : H Ω} {Z : ℝ → H Ω} {v : V Ω d} {g : Lp (H1 Ω) 2 (time d)}
    (h : Solution l 1 x Z f g v U) (l' : VelocityInterpolation Ω M) :
    Solution l' 1 x Z f g v U := by
  obtain ⟨ht,L,B,hL,hB,hp,h₀,hv,he,hr⟩ := h
  refine ⟨ht,L,B,hL,hB,hp,h₀,hv,he,?_⟩
  intro t h z
  unfold Cone.Rough.rhs
  rw [velocityRHS_indep l' l]
  exact hr t h z

theorem same_trace {g' : Signals c d} (hg : JointTrace c φ α g)
    (hg' : JointTrace c φ α g') : g = g' := by
  apply Lp.ext
  filter_upwards [hg,hg'] with t h h'
  exact Lp.ext (h.trans h'.symm)

theorem traces (hφ : Inlet.Trace c φ)
    (hA : Continuous (fun i : K × ℝ => A i.1 i.2)) (d : ℝ) :
    ∃ G : C(K,Signals c d), ∀ k, JointTrace c φ (A k) (G k) := by
  let w := (Cone.Inlet.trace_Lp hφ).toLp φ
  have he : ⇑w =ᵐ[Cone.Inlet.ds c] φ := (Cone.Inlet.trace_Lp hφ).coeFn_toLp
  have hc : Continuous fun i : K × ℝ => A i.1 i.2 • w := hA.smul continuous_const
  obtain ⟨G,hG,hg⟩ := joint_on_compact (time d) isCompact_Icc
    (ae_restrict_mem measurableSet_Icc) hc
  refine ⟨⟨G,hG⟩,fun k => ?_⟩
  filter_upwards [hg k] with t ht
  change ⇑(G k t) =ᵐ[Cone.Inlet.ds c] _
  rw [ht]
  filter_upwards [Lp.coeFn_smul (A k t) w,he] with y hy hy'
  rw [hy,Pi.smul_apply,smul_eq_mul,hy']

end SingleControl.JointWall
