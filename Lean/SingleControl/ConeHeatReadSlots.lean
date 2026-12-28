module
public import SingleControl.ConeHeatBounds
public import SingleControl.PulseMotionMaterial
public import SingleControl.PulseGridSlices

/-! # Observation certificates for ordinary smooth scalar pulse trains -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open Planar.WallData (read read_ae)
set_option maxHeartbeats 1400000

variable {Ω Γ : Set Plane} {Y : Plane → Plane} {ζ : Plane → ℝ} {M : Scalar Ω →L[ℝ] H Ω}
  {z r : Scalar Ω} {D Y₀ : H Ω}
variable {s : Slot} {t : ℝ}

open SingleControl.Cone.Rough
variable {L δ θ : ℝ} {f : Frame L} {A E : Set Plane}
  {c : Arcs (interior A) Γ} {p : Densities c} {φ : ℝ → ℝ}
  {h : Domain (interior A) Γ} {a : Setup f c p φ} {C D₀ : ℝ}

variable {α : ℝ → ℝ} {T : ℝ} {F : ℝ → H (interior A)} {x : X (interior A)}
  {W : ℝ → Scalar (interior A)} {G P : ℝ → H (interior A)}

variable {ι : Type*} [Fintype ι] {S : ι → Slot} {Δ K : ℝ}
  {g : Signals c T} {F₀ : Lp (H (interior A)) 2 (time T)}

variable {R : ℝ → Scalar (interior A) →L[ℝ] H (interior A)}
  {B : V (interior A) T →L[ℝ] Load (interior A) T}
  {v : V (interior A) T} {N H₀ γ β : ℝ} {Z : ℝ → Scalar (interior A)}

variable {m n : ℕ} {d : ListData m} {x₀ H₀ : ℝ} {hh : 0 < H₀}

variable {l : VelocityInterpolation (interior A) K}
  {y₀ b₀ : ℝ} {v₀ : X (interior A)} {u : ℝ → H (interior A)}
  {g' : Signals c T} {e : Fin m → Rough.BoundaryData c}

variable {w₀ : Scalar (interior A)}

variable {U V₀ : Type} [TopologicalSpace U] [TopologicalSpace V₀]
  {X₀ : C(U,X (interior A))} {D : Program V₀ m} {κ : U → V₀}
  {F₁ : C(U,Reset.Drive (interior A) T)} {A₁ : U → ℝ → ℝ}
  {q : C(U,Scalar (interior A))} {G₀ G₁ : C(U,Signals c T)} {ε : ℝ}


variable {I : Set ℝ} {A₀ B₀ X₁ : ℝ}

open SlotEnergy

theorem Setup.read_observed (a : Setup f c p φ) (tube : Tube f A E δ)
    (h : Domain (interior A) Γ) (hφ : SingleControl.Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0)
    (hT : 0 < T) (hα : Control T T α) (hg : JointTrace c φ α g)
    (hr : Multiplies T (fun t => α t • a.Y₀) R) (hB : Transported B R)
    (hm : ∀ᵐ x ∂volume.restrict (interior A), ‖a.Y₀ x‖ ≤ N)
    (hy : Velocity T N (fun t => α t • a.Y₀))
    (hα₀ : ∀ t ∈ Icc 0 T, |α t| ≤ A₀) (hα' : ∀ t ∈ Icc 0 T, |deriv α t| ≤ A₀)
    (hl : SmoothLift (a.value h) (a.diff h) B₀)
    (hf : d.Fine H₀) (hx : 0 ≤ x₀) (ht : x₀+n*H₀ ≤ T)
    (hc : 0 ≤ C) (hn : 0 ≤ N) (ha : 0 ≤ A₀) (hb : d.coefficient ≤ X₁)
    (hF : (∫ t in Icc 0 T, ‖F₀ t‖^2) ≤ X₁)
    (hp : ∀ i, ∀ b : Packet h a (d.slots (n := n) x₀ H₀ hh i),
      TimePacket h (d.slots x₀ H₀ hh i).r C (d.slots x₀ H₀ hh i).stop b.Q b.flow)
    (hg' : JointTrace c φ (α + train (d.slots (n := n) x₀ H₀ hh)) g')
    (hv : JointWall.Reads h a.Y₀ (start x) F₀ (α + train (d.slots (n := n) x₀ H₀ hh)) g' w₀) :
    Observed h f a.Y (fun _ => fullTrace f a.θ φ) a.Y₀
      (allowance h (a.value h) a.Y₀ (a.diff h) A₀ B₀ C T X₁) C N x₀ d n H₀ hh
      (inputs h x F₀ g B) w₀ := by
  have hd := d.packed (Δ := T) hh hf hx (by simpa using hx) ht
  have hs := (hd.background hα).1
  have hz : (α + train (d.slots (n := n) x₀ H₀ hh)) 0 = 0 := by
    apply Function.notMem_support.mp
    intro hu
    have ht' := (hs.support (subset_tsupport _ hu)).1
    exact (lt_irrefl (0:ℝ)) (by simpa only [sub_self] using ht')
  refine (a.read_motion h hφ hne hT hs.smooth hz hg' hv).elim ?_
  intro W hw
  obtain ⟨G,P,hu,he⟩ := hw
  let b := fun i => Classical.choice (a.packet tube h (d.slots (n := n) x₀ H₀ hh i))
  have hq := fun i => hp i (b i)
  have hj := hu.material hd b hy.bound hα.smooth hα₀ hα' hl (Lp.memLp F₀)
  have hd' (i) : MemLp (b i).D 2 (volume.restrict
      (Flux.times (d.slots x₀ H₀ hh i).stop (d.slots x₀ H₀ hh i).r)) :=
    (b i).grad.memLp_of_subset_isCompact isCompact_Icc measurableSet_Icc (Subset.refl _)
  have hv' := hj.slices hf hx ht hq hd' hc hn ha hb hF
  subst w₀
  exact hu.observed hd b hg .rfl hr hB hm hy hq (Classical.choice hv')

end SingleControl.Cone.Passive
