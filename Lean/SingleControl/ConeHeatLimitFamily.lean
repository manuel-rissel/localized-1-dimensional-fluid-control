module
public import SingleControl.ConeHeatRead

/-! # A common mesh for continuous families of effective endpoint vorticities -/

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


theorem curl_tolerance (h : Domain Ω Γ) (hε : 0 < ε) :
    ∃ r > 0, ∀ p q, ‖reconstruction h.curl_bijective p -
      reconstruction h.curl_bijective q‖ < r → ‖p-q‖ < ε := by
  obtain ⟨r,hr,he⟩ := Metric.uniformContinuous_iff.mp (curl Ω).uniformContinuous ε hε
  refine ⟨r,hr,fun p q ht => ?_⟩
  have hz := he (show dist (reconstruction h.curl_bijective p)
    (reconstruction h.curl_bijective q) < r by rwa [dist_eq_norm])
  rwa [curl_reconstruction,curl_reconstruction,dist_eq_norm] at hz

theorem Setup.uniform_limit [CompactSpace U] (a : Setup f c p φ)
    (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    (hφ : SingleControl.Inlet.Trace c φ) (hA : Continuous (fun z : U × ℝ => A₁ z.1 z.2))
    (hκ : Continuous κ) (hD : ∀ j, Continuous (fun z : V₀ × ℝ => D.g z.1 j z.2))
    (hG : ∀ k, JointTrace c φ (A₁ k) (G₀ k)) (h₀ : ∀ k t, t ∈ Icc b₀ T → A₁ k t = 0)
    (he : ∀ j, Generated p φ D.base j (e j))
    (hg : ∀ k, ActiveSum (D.data (κ k)) x₀ y₀ e (G₁ k))
    (hq : ∀ k, JointWall.Reads h a.Y₀ (start (X₀ k)) (F₁ k) (A₁ k) (G₀ k + G₁ k) (q k))
    (hx : 0 ≤ x₀) (hb : 0 < b₀) (hy : y₀ < b₀) (ht : b₀ < T)
    (hc : 0 ≤ C) (hm : 0 ≤ N) (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ (B : U → JointWall.Drift (interior A) T)
      (R : U → ℝ → Scalar (interior A) →L[ℝ] H (interior A)),
      (∀ k, Multiplies T (fun t => A₁ k t • a.Y₀) (R k) ∧ Transported (B k) (R k)) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ (hr : 0 < r) (n : ℕ), x₀ + n*r = y₀ →
        ∀ k w₀, Observed h f a.Y (fun _ => fullTrace f a.θ φ) a.Y₀ β C N x₀
          (D.data (κ k)) n r hr (inputs h (X₀ k) (F₁ k) (G₀ k) (B k)) w₀ →
            ‖w₀ - q k‖ < ε := by
  obtain ⟨M,_,B,R,hB,hr⟩ := JointWall.drifts h a.lift hA T
  obtain ⟨K,⟨l⟩⟩ := h.velocity_interpolation
  let Z := fun k => reconstruction h.curl_bijective (q k)
  let I := fun k => inputs h (X₀ k) (F₁ k) (G₀ k) (B k)
  have hc' : Continuous Z := (reconstruction h.curl_bijective).continuous.comp q.continuous
  have hi : Inputs.Family I := input_family h X₀.continuous F₁.continuous G₀.continuous hB
  have ha (k) : (I k).Admissible b₀ M :=
    input_admissible (a := a) h _ _ (hG k) hb.le (h₀ k)
      (hr k).1 (hr k).2.1 (hr k).2.2
  have hz (k) : Target tube a.Y (fun _ => fullTrace f a.θ φ) (D.data (κ k))
      x₀ y₀ l (I k) (Z k) :=
    a.read_target (d := D.data (κ k)) tube h hφ (hr k).1 (hr k).2.1 he (hg k) (hq k) l
  obtain ⟨r,hr',he'⟩ := curl_tolerance h hε
  have hu := tube.uniform_terminal (B := D) (lift := a.Y₀) (Δ := T) h a.field.smooth
    (fun _ => a.aligned.smooth hφ) (fun _ => fullTrace_periodic f a.θ φ)
    (fun k => a.solves tube h (D.data (κ k))) hD hκ hi ha hc' hz hx hb hy ht
    (by simpa using hx) hc hm hβ hr'
  refine ⟨B,R,fun k => ⟨(hr k).1,(hr k).2.1⟩,?_⟩
  filter_upwards [hu] with r hu'
  exact fun hh n hn k w hw => he' w (q k) (hu' hh n hn k w hw)

end SingleControl.Cone.Passive
