module
public import SingleControl.AppendixWallCancel

/-! # Integrated balance of simultaneous pulses on arbitrary backgrounds -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

open Planar.WallData (read read_ae trace_iff)
variable {L δ C C₁ : ℝ} {f : Frame L} {A E Ω Γ : Set Plane} {h : Domain (interior A) Γ}
  {Y : Plane → Plane} {V : H (interior A)} {v : H1 (interior A)}
  {M : Scalar (interior A) →L[ℝ] H (interior A)}
  {s : Switched.Stream} {a : ℝ → ℝ} {g : ℝ → Plane → ℝ} {T t Δ : ℝ}
  {ι : Type*} [Fintype ι] {S : ι → Slot} {φ : ι → ℝ → ℝ} {p : ι → Switched.Stream}
  {x : Scalar (interior A)} {W : ℝ → Scalar (interior A)} {D F : ℝ → H (interior A)}
  {u : ℝ → H1 (interior A)}

def wallPair {Ω : Set Plane} (z : Trace Ω) (t : ℝ) (w : X Ω) :=
  ⟪val Ω w,turnField Ω (z.grad t)⟫_ℝ + ⟪curl Ω w,z.g t⟫_ℝ

theorem trace_pair (dom : Domain Ω Γ) {z : Trace Ω} {Z : Scalar Ω} {D : H Ω}
    (hg : DirichletGraph (Z-z.g t) (D-z.grad t)) : TracePair Z D (wallPair z t) := by
  intro w
  have he := poisson_pair dom hg w
  rw [real_inner_comm,real_inner_comm (curl Ω w),map_sub,inner_sub_right,inner_sub_right] at he
  unfold wallPair
  linarith

def wall (dom : Domain Ω Γ) (hg : ContDiff ℝ ∞ (Function.uncurry g)) : Trace Ω :=
  (data ⟨0,contDiff_const⟩ (continuous_const (y := (0:ℝ))) hg).wall dom ()

theorem valid (dom : Domain Ω Γ) (hg : ContDiff ℝ ∞ (Function.uncurry g)) (T : ℝ) :
    (wall dom hg).Valid T :=
  (data ⟨0,contDiff_const⟩ (continuous_const (y := (0:ℝ))) hg).wall_valid dom () T

theorem physical (hc : curlJet (interior A) v.val = 0)
    (hv : ⇑(v.val 0) =ᵐ[volume.restrict (interior A)] fun x => vector (Extension.field s.ψ x))
    (b : ∀ i, WallPacket h f (Extension.field s.ψ) (v.val 0) (φ i) (p i) (S i))
    (r : Planar.WallData.Solution h 1 T F (normalSignal h s (a + train S))
      (excitation g S p) x W D u) :
    ∃ P, PhysicalBalance h T S W (fun i => (b i).Q) (fun t => a t • v.val 0)
      (v.val 0) F D P (fun i => (b i).D) := by
  obtain ⟨P,hP,hf,he⟩ := r.transport
  simp only [one_smul] at hf he
  refine ⟨P,r.continuous,?_,hf,he,fun i => (b i).balance⟩
  filter_upwards [hP,ae_restrict_mem measurableSet_Icc] with t ht hi
  rw [physical_velocity h s hv hc r hi] at ht
  filter_upwards [ht,Lp.coeFn_add (recover h (W t)) ((a+train S) t • v.val 0),
    Lp.coeFn_smul ((a + train S) t) (v.val 0),Lp.coeFn_smul (a t) (v.val 0)]
    with y hy hu h₁ h₂
  rw [hy,hu,Pi.add_apply,h₁,Pi.smul_apply,Pi.add_apply,add_smul,h₂,Pi.smul_apply,add_assoc]

theorem balance (hc : curlJet (interior A) v.val = 0)
    (hv : ⇑(v.val 0) =ᵐ[volume.restrict (interior A)] fun x => vector (Extension.field s.ψ x))
    (hm : Cone.Passive.Field M (Extension.field s.ψ))
    (hp : Packed T Δ S) (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (b : ∀ i, WallPacket h f (Extension.field s.ψ) (v.val 0) (φ i) (p i) (S i))
    (r : Planar.WallData.Solution h 1 T F (normalSignal h s (a + train S))
      (excitation g S p) x W D u)
    (hf : MemLp F 2 (time T)) {B N : ℝ} (ha : Continuous a)
    (hN : Velocity T N (fun t => a t • v.val 0))
    (ha' : ∀ t ∈ Icc 0 T, |a t| ≤ B) (hz : ∀ t ∈ Icc 0 T, ‖(wall h hg).g t‖ ≤ B)
    (hl : ∀ t ∈ Icc 0 T, SmoothLift ((wall h hg).g t) ((wall h hg).grad t) B) :
    ∃ P, Balance h S T B N W (fun i => (b i).Q) (v.val 0) a F D P (fun i => (b i).D)
      (wall h hg) := by
  obtain ⟨P,hP⟩ := physical hc hv b r
  refine ⟨P,hP,⟨M,hm.multiplier,?_⟩,hN.bound,ha,ha',hz,hl,valid h hg T,
    reduced_graph hp hg b r.trace,r.dissipation,hf⟩
  intro w
  filter_upwards [hv,hm.acts w] with x hx he
  rw [he,hx]

end SingleControl.AppendixWall
