module
public import SingleControl.AppendixWallObserved

/-! # One mesh for compact families of prescribed wall data -/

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

variable {U : Type} [TopologicalSpace U] {D₁ : Program U m}

theorem uniform_packets (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    (hy : ContDiff ℝ ∞ Y) (v : H (interior A))
    (hφ : ∀ j, ContDiff ℝ ∞ (χ j)) (hper : ∀ j, Function.Periodic (χ j) L)
    (q : Fin m → Switched.Stream) (D : Program U m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ (hr : 0 < r) (y : ℝ) (n : ℕ) (k : U)
      (i : Fin n × Fin m) (b : WallPacket h f Y v (χ i.2) (q i.2) ((D.data k).slots y r hr i)),
      TimePacket h ((D.data k).slots y r hr i).r C ((D.data k).slots y r hr i).stop
        b.Q b.flow := by
  obtain ⟨C,hC,hb⟩ := packet_bounds (p := q) tube h hy v hφ hper D.base
  obtain ⟨η,hη,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb
  have ht : Tendsto (fun r => r*(D.base.G+1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const (D.base.G+1)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hη),Ioo_mem_nhdsGT zero_lt_one] with r hm hu
  intro hr y n k i b
  let s := (D.data k).slots y r hr i
  have hi : s.r ∈ Ioo 0 η := ⟨s.pos,((D.data k).radius_bounds y hr hu.2.le i).2.trans_lt hm⟩
  exact he hi i.2 s rfl rfl rfl b

/-- All hypotheses here concern unpulsed inputs or fixed scalar profiles.
In particular the physical solution is constructed, and every such solution
admits an observation with the same constants. -/
theorem experiment (tube : Tube f A E δ)
    (hc : curlJet (interior A) v.val = 0)
    (hv : ⇑(v.val 0) =ᵐ[volume.restrict (interior A)] fun x => vector (Extension.field s.ψ x))
    (hm : Cone.Passive.Field M (Extension.field s.ψ))
    (hw : ∀ j t, (q j).ψ (f.point t) = χ j t)
    (hT : 0 < T) (hf : d.Fine r) (hy : 0 ≤ y) (ht : y+n*r ≤ T)
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (ha : Continuous a) (hN : Velocity T N (fun t => a t • v.val 0))
    (ha' : ∀ t ∈ Icc 0 T, |a t| ≤ B) (hz : ∀ t ∈ Icc 0 T, ‖(wall h hg).g t‖ ≤ B)
    (hl : ∀ t ∈ Icc 0 T, SmoothLift ((wall h hg).g t) ((wall h hg).grad t) B)
    (hL : ∀ᵐ x ∂volume.restrict (interior A), ‖v.val 0 x‖ ≤ N)
    (hI : BodyWall I.body (wallPair (wall h hg)) I.F)
    (hD : DriftLoad (fun t => a t • v.val 0) I.B) (hx : recover h x = I.x)
    (hC : 0 ≤ C) (hn : 0 ≤ N) (hB : 0 ≤ B) (hb : d.coefficient ≤ X₀)
    (hF : (∫ t in Icc 0 T, ‖background (wall h hg) I.body t‖^2) ≤ X₀)
    (hp : ∀ i, ∀ b : WallPacket h f (Extension.field s.ψ) (v.val 0) (χ i.2) (q i.2)
      (d.slots (n := n) y r hr i), TimePacket h (d.slots y r hr i).r C
        (d.slots y r hr i).stop b.Q b.flow) :
    let p := d.slots (n := n) y r hr
    let sol := Planar.WallData.Solution h 1 T I.body (normalSignal h s (a+train p))
      (excitation g p (fun i => q i.2)) x
    (∃ W D u, sol W D u) ∧ ∀ W D u, sol W D u →
      Observed h f (Extension.field s.ψ) χ (v.val 0)
        (quota h (v.val 0) B C T X₀) C N y d n r hr I (W T) := by
  let p := d.slots (n := n) y r hr
  have hd := d.packed (Δ := T) hr hf hy (by simpa using hy) ht
  obtain ⟨W,D,u,hu,_⟩ := smooth_solution h s (ha.add hd.control.smooth.continuous)
    (smooth_excitation hg p (fun i => q i.2)) hT (Lp.memLp I.body) x
  let b := fun i => Classical.choice (packet hm hv (hw i.2) tube h (p i))
  exact ⟨⟨W,D,u,hu⟩,fun _ _ _ H => observed hc hv hm hf hy ht hg b H ha hN ha' hz hl hL hI
    hD hx hC hn hB hb hF (fun i => hp _ (b i))⟩

end SingleControl.AppendixWall
