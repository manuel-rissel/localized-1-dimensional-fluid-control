module
public import SingleControl.ConeHeatObserved
public import SingleControl.PulseUniformTerminal

/-! # Identification of the limit target for compact families of background inputs -/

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


theorem input_admissible (h : Domain (interior A) Γ) (x : X (interior A))
    (F₀ : Lp (H (interior A)) 2 (time T))
    (hg : JointTrace c φ α g) (hb₀ : 0 ≤ b₀) (hoff : ∀ t ∈ Icc b₀ T, α t = 0)
    (hr : Multiplies T (fun t => α t • a.Y₀) R) (hb : Transported B R)
    (hB : Rough.Bounded B N) :
    (inputs h x F₀ g B).Admissible b₀ N :=
  ⟨val_mem _ _,hB,hg.bodyOnly h F₀ hr hb hb₀ hoff⟩

theorem Setup.target (a : Setup f c p φ) (tube : Tube f A E δ)
    (h : Domain (interior A) Γ) (hφ : SingleControl.Inlet.Trace c φ)
    (hr : Multiplies T (fun t => α t • a.Y₀) R) (hb : Transported B R)
    (he : ∀ j, Generated p φ d j (e j)) (hg : ActiveSum d x₀ y₀ e g')
    (hv : Rough.Solution l 1 (val (interior A) x) (fun t => α t • a.Y₀) F₀
      (wallSignal h c T (g+g')) v u)
    (hz : val (interior A) v₀ = u T) :
    Target tube a.Y (fun _ => fullTrace f a.θ φ) d x₀ y₀ l (inputs h x F₀ g B) v₀ := by
  refine ⟨fun j => functional h (e j),_,v,u,
    fun j => (a.aligned.functional_iff tube h a.flux hφ (he j)).mpr rfl,
    hg.effective h,?_,hz⟩
  have hw := hv.path hr hb
  change Path l 1 _ v (Rough.wallLoad h 1 F₀ (g+g')+B v) u at hw
  rw [load_add h 1 F₀ g] at hw
  exact hw


theorem input_family {U : Type} [TopologicalSpace U] (h : Domain (interior A) Γ)
    {x : U → X (interior A)}
    {F : U → Lp (H (interior A)) 2 (time T)} {g : U → Signals c T}
    {B : U → V (interior A) T →L[ℝ] Load (interior A) T}
    (hx : Continuous x) (hf : Continuous F) (hg : Continuous g) (hb : Continuous B) :
    Inputs.Family (fun k => inputs h (x k) (F k) (g k) (B k)) := by
  refine ⟨(val _).continuous.comp hx,?_,hb,hf⟩
  exact ((body (interior A) T).continuous.comp hf).add
    ((wallMap (interior A) T 1).continuous.comp ((wallSignal h c T).continuous.comp hg))

end SingleControl.Cone.Passive
