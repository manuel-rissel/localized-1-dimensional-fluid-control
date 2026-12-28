module
public import SingleControl.ConeHeatTarget
public import SingleControl.JointWallDrift

/-! # Identifying terminal vorticities for the effective and physical equations -/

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


def start {Ω : Set Plane} (x : X Ω) : Solenoidal Ω := ⟨val Ω x,val_mem Ω x⟩

theorem start_continuous (Ω : Set Plane) : Continuous (start (Ω := Ω)) :=
  (val Ω).continuous.subtype_mk _

theorem Motion.read (u : Motion h a T x F α W G P)
    (hg : JointTrace c φ α g) (hα : Continuous α) (hf : ⇑F₀ =ᵐ[time T] F) :
    JointWall.Reads h a.Y₀ (start x) F₀ α g (W T) := by
  obtain ⟨K,⟨l⟩⟩ := h.velocity_interpolation
  refine (u.solution hg hα hf l).elim ?_
  intro v hv
  exact ⟨K,l,v,_,hv,rfl⟩

theorem Setup.read_target (a : Setup f c p φ) (tube : Tube f A E δ)
    (h : Domain (interior A) Γ) (hφ : SingleControl.Inlet.Trace c φ)
    (hr : Multiplies T (fun t => α t • a.Y₀) R) (hb : Transported B R)
    (he : ∀ j, Generated p φ d j (e j)) (hg : ActiveSum d x₀ y₀ e g')
    (hv : JointWall.Reads h a.Y₀ (start x) F₀ α (g+g') w₀) (l : VelocityInterpolation (interior A) K) :
    Target tube a.Y (fun _ => fullTrace f a.θ φ) d x₀ y₀ l (inputs h x F₀ g B)
      (reconstruction h.curl_bijective w₀) := by
  obtain ⟨_,_,v,U,hu,hz⟩ := hv
  exact a.target tube h hφ hr hb he hg (JointWall.switch hu l) hz.symm


theorem Setup.read_motion (a : Setup f c p φ)
    (h : Domain (interior A) Γ) (hφ : SingleControl.Inlet.Trace c φ)
    (hne : ∃ y, φ y ≠ 0) (hT : 0 < T) (hα : ContDiff ℝ ∞ α) (h₀ : α 0 = 0)
    (hg : JointTrace c φ α g) (hv : JointWall.Reads h a.Y₀ (start x) F₀ α g w₀) :
    ∃ W G P, Motion h a T x F₀ α W G P ∧ W T = w₀ := by
  refine (a.motion h hφ hne hT hα h₀ x (Lp.memLp F₀)).elim ?_
  intro W hw
  obtain ⟨G,P,hu⟩ := hw
  have he := (hu.read hg hα.continuous (F₀ := F₀) .rfl).unique hv a.lift hα.continuous hT.le
  exact ⟨W,G,P,hu,he⟩

end SingleControl.Cone.Passive
