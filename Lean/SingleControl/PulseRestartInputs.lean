module
public import SingleControl.PassiveTraceLoads
public import SingleControl.PulseRestart
public import SingleControl.PulsePassageMotion
public import SingleControl.PassiveTraceWind
public import SingleControl.PulseBackground
public import SingleControl.AppendixWallLift

/-! # Smooth inputs on a finite mesh -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.AppendixWall (wallPair wall)
open SingleControl.Mesh (rate)
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse.Cartesian.SlotEnergy SingleControl.ImpulseGeneral
open SingleControl.PassiveTrace (Packet)
variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ} {v : H1 (interior A)}
  {s : Switched.Stream} {ι : Type} [Fintype ι] {p : ι → Slot}
  {T K B h δ : ℝ} {l : VelocityInterpolation (interior A) K}
  {F : ℝ → H (interior A)} {β : ℝ → ℝ} {g : Flow} {σ : ι → ℝ → ℝ} {φ : ι → Flow}
  {D G : Load (interior A) T} {M : ℝ → Scalar (interior A) →L[ℝ] H (interior A)}
  {bg : Background (interior A) T B β F}


/-- The given data of the finite pulse problem. The transport maps, the
normal signal and the boundary vorticity can vary independently.
The background wall values use a smooth extension to the plane. -/
structure Inputs (dom : Domain (interior A) Γ) (s : Switched.Stream)
    (v : H1 (interior A)) (T δ h B : ℝ) (p : ι → Slot) (F : ℝ → H (interior A))
    (β : ℝ → ℝ) (g : Flow) (σ : ι → ℝ → ℝ) (φ : ι → Flow) where
  time_pos : 0 < T
  harmonic : curlJet (interior A) v.val = 0
  field : ⇑(v.val 0) =ᵐ[volume.restrict (interior A)] fun x => vector (Extension.field s.ψ x)
  bounded : ∀ᵐ x ∂volume.restrict (interior A), ‖v.val 0 x‖ ≤ B
  speed : ∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict (interior A),
    ‖(β t • v.val 0 : H (interior A)) x‖ ≤ B
  bg : Ambient dom T B β F g
  packed : Packed T T p
  schedule : History.Started Finset.univ (begins p) (ends p) δ h T
  last : ∀ i, (p i).stop < T
  radius : ∀ i, (p i).r ≤ B*h
  timing : ∀ i, (p i).bound = 0
  signal : ∀ i, ContDiff ℝ ∞ (σ i)
  support : ∀ i, Function.support (σ i) ⊆ (p i).window
  trace : ∀ i, ContDiff ℝ ∞ (Function.uncurry (φ i))
  inside : ∀ i, tsupport (φ i) ⊆ (p i).window
  amplitude : ∀ i, ∀ t ∈ Flux.times (p i).stop (p i).r, |σ i t| ≤ B / (p i).r
  height : ∀ i, ∀ t ∈ Flux.times (p i).stop (p i).r,
    ∀ x ∈ frontier A, |φ i t x| ≤ B / (p i).r
  motion : ∀ i, PartialMotion A B h (p i).r
  variation : ∀ i, (∫ t in Icc (origin (p i) (δ*h)) (p i).stop,
    ‖bg.background.d t‖) ≤ B

variable {J ε : ℝ} {f : Frame J}

theorem Inputs.wind (d : Inputs dom s v T δ h B p F β g σ φ) : Wind (v.val 0) := by
  obtain ⟨M,hM⟩ := bounded_multiplier (u := v.val 0) ⟨B,d.bounded⟩
  exact ⟨M,⟨v.val 0,hM,AppendixWall.stream_div dom s d.field⟩,hM⟩

theorem Inputs.packets (d : Inputs dom s v T δ h B p F β g σ φ) (tube : Tube f A E ε) :
    ∃ q : ∀ i, Packet dom (Extension.field s.ψ) (v.val 0) B (p i) (σ i) (φ i),
      ∀ i, ∀ t ∈ Flux.times (p i).stop (p i).r,
        EqOn ((q i).flow t) (φ i t) (frontier A) := by
  have e (i) : Nonempty (Packet dom (Extension.field s.ψ) (v.val 0) B (p i) (σ i) (φ i)) :=
    PassiveTrace.of_wind tube dom d.wind (Extension.field_smooth s.smooth)
      d.field (d.signal i) (d.trace i) (d.inside i) (d.amplitude i) (d.height i)
  exact ⟨fun i => Classical.choice (e i),fun i => (Classical.choice (e i)).wall⟩

theorem Inputs.signal_continuous (d : Inputs dom s v T δ h B p F β g σ φ) :
    Continuous (β + ∑ i, σ i) := by
  have hc : Continuous (∑ i, σ i) := by
    rw [show (∑ i, σ i) = fun t => ∑ i, σ i t from by ext t; rw [Finset.sum_apply]]
    exact continuous_finsetSum _ (fun i _ => (d.signal i).continuous)
  exact d.bg.control.add hc

theorem Inputs.multipliers (d : Inputs dom s v T δ h B p F β g σ φ)
    (α : ℝ → ℝ) :
    ∃ N, Multiplies T (fun t => α t • v.val 0) N := by
  obtain ⟨U,_,hU⟩ := d.wind
  refine ⟨fun t => α t • U,Eventually.of_forall (fun t z => ?_)⟩
  change ∀ᵐ x ∂volume.restrict (interior A), (α t • U z : H (interior A)) x =
    z x • (α t • v.val 0 : H (interior A)) x
  filter_upwards [Lp.coeFn_smul (α t) (U z),hU z,Lp.coeFn_smul (α t) (v.val 0)]
    with x h₁ h₂ h₃
  rw [h₁,h₃,Pi.smul_apply,Pi.smul_apply,h₂,smul_comm]

theorem Inputs.prepare (d : Inputs dom s v T δ h B p F β g σ φ) :
    ∃ D M, Data dom s v T F (β + ∑ i, σ i) (g + ∑ i, φ i) D M := by
  let α := β + ∑ i, σ i
  obtain ⟨D,hD⟩ := PassiveTrace.body_wall dom
    (PassiveTrace.train_smooth d.bg.smooth d.trace) d.bg.force
  obtain ⟨M,hM⟩ := d.multipliers α
  refine ⟨D,M,d.harmonic,d.field,d.bg.force,d.signal_continuous,
    PassiveTrace.train_smooth d.bg.smooth d.trace,hM,?_,hD⟩
  filter_upwards with t
  refine ⟨‖α t‖ * B, mul_nonneg (norm_nonneg _) d.bg.positive, ?_⟩
  filter_upwards [Lp.coeFn_smul (α t) (v.val 0), d.bounded] with x hx he
  change ‖(α t • v.val 0 : H (interior A)) x‖ ≤ _
  rw [hx,Pi.smul_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

private theorem transported_exists {Z : ℝ → H (interior A)} (hb : Velocity T B Z) :
    ∃ (N : ℝ → Scalar (interior A) →L[ℝ] H (interior A))
      (P : V (interior A) T →L[ℝ] Load (interior A) T),
      Multiplies T Z N ∧ Transported P N :=
  hb.spatial.elim fun N hN =>
    (hN.transport hb isOpen_interior).elim fun P hP => ⟨N,P,hN,hP⟩

theorem Inputs.background (d : Inputs dom s v T δ h B p F β g σ φ) :
    ∃ (N : ℝ → Scalar (interior A) →L[ℝ] H (interior A))
      (P : V (interior A) T →L[ℝ] Load (interior A) T),
      Multiplies T (fun t => β t • v.val 0) N ∧ Transported P N := by
  apply transported_exists (B := B)
  exact ⟨(d.bg.control.smul (continuous_const (y := v.val 0))).aestronglyMeasurable, d.speed⟩

end SingleControl.PulseRestart
