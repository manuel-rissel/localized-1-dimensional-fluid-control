module
public import SingleControl.ConeHeatFinite
public import SingleControl.ConeHeatLimitFamily

/-! # Uniform constants for compact families of data -/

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

theorem jet_bounds [CompactSpace U] (hA : Background T T I A₁) :
    ∃ A₀ ≥ 0, ∀ k, (∀ t ∈ Icc 0 T, |A₁ k t| ≤ A₀) ∧
      ∀ t ∈ Icc 0 T, |deriv (A₁ k) t| ≤ A₀ := by
  have hs := (isCompact_univ (X := U)).prod (isCompact_Icc (a := 0) (b := T))
  obtain ⟨a,ha⟩ := hs.exists_bound_of_continuousOn (hA.joint 0).continuousOn
  obtain ⟨b,hb⟩ := hs.exists_bound_of_continuousOn (hA.joint 1).continuousOn
  refine ⟨max 0 (max a b), le_max_left _ _, fun k => ⟨?_,?_⟩⟩
  · intro t ht
    simpa using (ha (k,t) ⟨mem_univ _,ht⟩).trans ((le_max_left _ b).trans (le_max_right 0 _))
  · intro t ht
    simpa using (hb (k,t) ⟨mem_univ _,ht⟩).trans ((le_max_right a _).trans (le_max_right 0 _))

theorem force_bound [CompactSpace U] (F₁ : C(U,Reset.Drive Ω T)) (M : ℝ) :
    ∃ X₁, M ≤ X₁ ∧ ∀ k, (∫ t in Icc 0 T, ‖F₁ k t‖^2) ≤ X₁ := by
  obtain ⟨r,hr⟩ := isCompact_univ.exists_bound_of_continuousOn F₁.continuous.continuousOn
  refine ⟨max M (r^2),le_max_left _ _,fun k => ?_⟩
  have hz := pow_le_pow_left₀ (norm_nonneg _) (hr k (mem_univ _)) 2
  rw [Lp.norm_sq_eq_integral_norm_sq] at hz
  exact hz.trans (le_max_right _ _)

theorem Setup.field_bound [CompactSpace U] (a : Setup f c p φ)
    (h : Domain (interior A) Γ) (hA : Continuous (fun z : U × ℝ => A₁ z.1 z.2)) (T : ℝ) :
    ∃ N ≥ 0, (∀ᵐ x ∂volume.restrict (interior A), ‖a.Y₀ x‖ ≤ N) ∧
      ∀ k, Velocity T N (fun t => A₁ k t • a.Y₀) := by
  obtain ⟨B,hb,hy⟩ := JointWall.harmonic_bound h a.lift
  obtain ⟨M,_,hm,_⟩ := JointWall.harmonic_family h a.lift (A := A₁) hA T
  refine ⟨max B M,hb.trans (le_max_left _ _),?_,fun k => ⟨(hm k).measurable,?_⟩⟩
  · exact hy.mono fun _ ho => ho.trans (le_max_left _ _)
  exact (hm k).bound.mono fun _ ht => ht.mono fun _ hz => hz.trans (le_max_right _ _)

end SingleControl.Cone.Passive
