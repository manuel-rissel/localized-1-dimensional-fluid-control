module
public import SingleControl.AppendixWallBalance

/-! # Observation of the full physical solution under a multiprofile train -/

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

open SingleControl.Cone.Passive (linear_load)
open SingleControl.Pulse.Cartesian (Inputs)
variable {m n : ℕ} {d : ListData m} {y r K B N X₀ : ℝ} {hr : 0 < r}
  {χ : Fin m → ℝ → ℝ} {q : Fin m → Switched.Stream}
  {I : Inputs (interior A) T}

theorem observed
    (hc : curlJet (interior A) v.val = 0)
    (hv : ⇑(v.val 0) =ᵐ[volume.restrict (interior A)] fun x => vector (Extension.field s.ψ x))
    (hm : Cone.Passive.Field M (Extension.field s.ψ))
    (hf : d.Fine r) (hy : 0 ≤ y) (ht : y+n*r ≤ T)
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (b : ∀ i, WallPacket h f (Extension.field s.ψ) (v.val 0) (χ i.2) (q i.2)
      (d.slots (n := n) y r hr i))
    (hu : Planar.WallData.Solution h 1 T I.body (normalSignal h s (a + train (d.slots (n := n) y r hr)))
      (excitation g (d.slots (n := n) y r hr) (fun i => q i.2)) x W D u)
    (ha : Continuous a) (hN : Velocity T N (fun t => a t • v.val 0))
    (ha' : ∀ t ∈ Icc 0 T, |a t| ≤ B) (hz : ∀ t ∈ Icc 0 T, ‖(wall h hg).g t‖ ≤ B)
    (hl : ∀ t ∈ Icc 0 T, SmoothLift ((wall h hg).g t) ((wall h hg).grad t) B)
    (hL : ∀ᵐ x ∂volume.restrict (interior A), ‖v.val 0 x‖ ≤ N)
    (hI : BodyWall I.body (wallPair (wall h hg)) I.F)
    (hD : DriftLoad (fun t => a t • v.val 0) I.B) (hx : recover h x = I.x)
    (hC : 0 ≤ C) (hn : 0 ≤ N) (hB : 0 ≤ B) (hb : d.coefficient ≤ X₀)
    (hF : (∫ t in Icc 0 T, ‖background (wall h hg) I.body t‖^2) ≤ X₀)
    (hp : ∀ i, TimePacket h (d.slots y r hr i).r C (d.slots y r hr i).stop (b i).Q (b i).flow) :
    Observed h f (Extension.field s.ψ) χ (v.val 0)
      (quota h (v.val 0) B C T X₀) C N y d n r hr I (W T) := by
  have hd := d.packed (Δ := T) hr hf hy (by simpa using hy) ht
  obtain ⟨P,hP⟩ := balance hc hv hm hd hg b hu (Lp.memLp _) ha hN ha' hz hl
  have hd' (i) : MemLp (b i).D 2 (volume.restrict
      (Flux.times (d.slots y r hr i).stop (d.slots y r hr i).r)) :=
    (b i).grad.memLp_of_subset_isCompact isCompact_Icc measurableSet_Icc (Subset.refl _)
  obtain ⟨hs⟩ := hP.slices hf hy ht hp hd' hC hn hB hb hF
  obtain ⟨w,hw,_⟩ := remainder_graph h _ hu.continuous (Q := fun i => (b i).Q)
    (fun i => (b i).cont)
  have he := linear_load h hI hD hw
  refine ⟨W,_,⟨_,_,_,_,_,_,_,_,_,hP.physical,hL,hN.measurable,hN.bound,
    hP.graph.mono (fun _ hg => trace_pair h hg),he,hp,hs⟩,
    rfl,hI,hD,?_,rfl,fun i => (b i).solves⟩
  rw [hu.initial,hx]

end SingleControl.AppendixWall
