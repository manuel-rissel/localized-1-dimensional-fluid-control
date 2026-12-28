module
public import SingleControl.PassiveTraceMesh

/-! Physical square-integrable body and wall data represented in the velocity test dual. -/

@[expose] public noncomputable section
namespace SingleControl.PassiveTrace
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Passive
open SingleControl.AppendixWall (smooth_slice smooth_time smooth_space)
open Planar.WallData (read read_ae)
open scoped ContDiff Topology InnerProductSpace
variable {Ω Γ : Set Plane} {Y : Plane → Plane} {M : Scalar Ω →L[ℝ] H Ω}
  {V₀ : H Ω} {s : Slot} {u g : Flow} {α : ℝ → ℝ} {T t : ℝ}
open Pulse.Cylinder (clock phase)
open SingleControl.ImpulseGeneral (unitSignal Source)
open SingleControl.Calibration (signedDrift)
open SingleControl.AppendixWall (wallPair wall trace_pair)
variable {A E : Set Plane} {δ C e : ℝ} {f : Frame e}
open SingleControl.Pulse.Cartesian.SlotEnergy (Wind)
variable {dom : Domain (interior A) Γ} {V : H (interior A)}

open SingleControl.Cone.Rough (time Load)
variable {ι : Type} [Fintype ι] {p : ι → Slot} {σ : ι → ℝ → ℝ} {φ : ι → Flow} {Δ : ℝ}
  {F G : Load (interior A) T} {body : ℝ → H (interior A)}

theorem pair_load {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (J : X →L[ℝ] E)
    {r : ℝ → E} (hr : MemLp r 2 (time T)) :
    ∃ D : ℝ → X →L[ℝ] ℝ, MemLp D 2 (time T) ∧ ∀ t w, D t w = ⟪J w,r t⟫_ℝ :=
  ⟨testPair J ∘ r,(testPair J).comp_memLp' hr,fun _ _ => rfl⟩

theorem dual_one {f : ℝ → H Ω} (hf : MemLp f 2 (time T)) :
    ∃ D : ℝ → X Ω →L[ℝ] ℝ, MemLp D 2 (time T) ∧ ∀ t w, D t w = ⟪val Ω w,f t⟫_ℝ :=
  pair_load (val Ω) hf

theorem dual_two {f : ℝ → Scalar Ω} (hf : MemLp f 2 (time T)) :
    ∃ D : ℝ → X Ω →L[ℝ] ℝ, MemLp D 2 (time T) ∧ ∀ t w, D t w = ⟪curl Ω w,f t⟫_ℝ :=
  pair_load (curl Ω) hf

def Bundled {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : ℝ) (f : ℝ → X → ℝ) : Prop :=
  ∃ D : ℝ → X →L[ℝ] ℝ, MemLp D 2 (time T) ∧ ∀ t w, D t w = f t w

private theorem square_plus {D : Type} [NormedAddCommGroup D] {u v : ℝ → D}
    (hu : MemLp u 2 (time T)) (hv : MemLp v 2 (time T)) : MemLp (u+v) 2 (time T) :=
  hu.add hv

theorem Bundled.plus {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : ℝ → X → ℝ) (hf : Bundled T f) (hg : Bundled T g) :
    Bundled T (fun t w => f t w + g t w) := by
  obtain ⟨D,hD,eD⟩ := hf
  obtain ⟨B,hB,eB⟩ := hg
  refine ⟨D+B,square_plus hD hB,?_⟩
  intro t w
  exact congrArg₂ (· + ·) (eD t w) (eB t w)

theorem Bundled.represent {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X → ℝ} (hf : Bundled T f) :
    ∃ G : Lp (X →L[ℝ] ℝ) 2 (time T), ∀ᵐ t ∂time T, ∀ w, G t w = f t w := by
  obtain ⟨D,hD,eD⟩ := hf
  refine ⟨hD.toLp D,?_⟩
  filter_upwards [hD.coeFn_toLp] with t ht
  rw [ht]
  exact eD t

theorem wall_dual {z : Planar.FreeControl.Trace Ω} (hz : z.Valid T) :
    Bundled T (wallPair z) := by
  have hd : MemLp (turnField Ω ∘ z.grad) 2 (time T) :=
    ((turnField Ω).continuous.comp_continuousOn hz.gradient).memLp_of_subset_isCompact
      isCompact_Icc measurableSet_Icc (Subset.refl _)
  have hg : MemLp z.g 2 (time T) :=
    hz.value.memLp_of_subset_isCompact isCompact_Icc measurableSet_Icc (Subset.refl _)
  exact Bundled.plus (fun t w => ⟪val Ω w,turnField Ω (z.grad t)⟫_ℝ)
    (fun t w => ⟪curl Ω w,z.g t⟫_ℝ) (dual_one hd) (dual_two hg)

theorem body_wall (dom : Domain (interior A) Γ)
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (hf : MemLp body 2 (time T)) :
    ∃ G : Load (interior A) T, BodyWall body (wallPair (wall dom hg)) G :=
  (Bundled.plus (fun t w => ⟪val (interior A) w,body t⟫_ℝ)
    (wallPair (wall dom hg)) (dual_one hf) (wall_dual (AppendixWall.valid dom hg T))).represent

end SingleControl.PassiveTrace
