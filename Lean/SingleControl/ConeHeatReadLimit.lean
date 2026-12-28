module
public import SingleControl.ConeHeatReadSlots

/-! # Uniform approximation by genuine single-profile responses -/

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

theorem Setup.read_limit [CompactSpace U] (a : Setup f c p φ)
    (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    (hφ : SingleControl.Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0)
    (hA : Background T T I A₁)
    (hκ : Continuous κ) (hD : ∀ j, Continuous (fun z : V₀ × ℝ => D.g z.1 j z.2))
    (hG : ∀ k, JointTrace c φ (A₁ k) (G₀ k)) (h₀ : ∀ k t, t ∈ Icc b₀ T → A₁ k t = 0)
    (he : ∀ j, Generated p φ D.base j (e j))
    (hg : ∀ k, ActiveSum (D.data (κ k)) x₀ y₀ e (G₁ k))
    (hq : ∀ k, JointWall.Reads h a.Y₀ (start (X₀ k)) (F₁ k) (A₁ k) (G₀ k + G₁ k) (q k))
    (hx : 0 ≤ x₀) (hb : 0 < b₀) (hy : y₀ < b₀) (ht : b₀ < T) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ (hr : 0 < r) (n : ℕ), x₀ + n*r = y₀ →
      ∀ k g w, JointTrace c φ (A₁ k + D.signals n x₀ r hr (κ k)) g →
        JointWall.Reads h a.Y₀ (start (X₀ k)) (F₁ k) (A₁ k + D.signals n x₀ r hr (κ k)) g w →
          ‖w - q k‖ < ε := by

  have hA' : Continuous (fun z : U × ℝ => A₁ z.1 z.2) := by simpa using hA.joint 0
  obtain ⟨A₀,ha,hj⟩ := jet_bounds hA
  obtain ⟨X₁,hx',hf⟩ := force_bound F₁ D.base.coefficient
  obtain ⟨B₀,hl⟩ := a.smooth_lift h
  obtain ⟨N,hn,hm,hv⟩ := a.field_bound h (A₁ := A₁) hA' T
  obtain ⟨C,hc,hp⟩ := a.uniform_packets tube h hφ D
  let β := allowance h (a.value h) a.Y₀ (a.diff h) A₀ B₀ C T X₁
  have hβ : 0 ≤ β := le_max_left _ _
  obtain ⟨B,R,hr,hu⟩ := a.uniform_limit (D := D) (A₁ := A₁) (X₀ := X₀)
    (F₁ := F₁) (G₀ := G₀) (G₁ := G₁) (q := q) tube h hφ hA' hκ hD hG h₀ he hg hq
    hx hb hy ht hc hn hβ hε
  filter_upwards [hu,hp,LocalPath.fine_grid D.base] with r hu' hp' hfin
  intro hh n he' k g w hg' hw
  have ht' : x₀+n*r ≤ T := he'.trans_le (hy.trans ht).le
  exact hu' hh n he' k w (a.read_observed (d := D.data (κ k)) (hh := hh) tube h hφ hne
    (hb.trans ht) (hA.valid k) (hG k) (hr k).1 (hr k).2 hm (hv k) (hj k).1 (hj k).2
    hl hfin hx ht' hc hn ha hx' (hf k) (hp' hh x₀ n (κ k)) hg' hw)

end SingleControl.Cone.Passive
