module
public import SingleControl.ClearanceBridgeLeg
import SingleControl.SignedIdentify

/-! # Stationary legs for zero vorticity trace

The harmonic stream vanishes on the boundary. Its field therefore vanishes
on the closed fluid. ODE uniqueness compares each supplied trajectory with
the constant solution, even if the extension moves exterior points.
-/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge
open Set LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reversal

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {s : Switched.Stream}

theorem weighted_zero_boundary (h : Weighted p 0 s) :
    ∀ x ∈ frontier Ω, s.ψ x = 0 := by
  intro x hx
  by_cases hi : x ∈ c.ξ '' Ioo 0 c.L
  · obtain ⟨r,hr,rfl⟩ := hi
    rw [h.2.1 r hr,Pi.zero_apply,mul_zero]
  exact h.2.2 x hx hi

theorem weighted_zero_mul_boundary {f : ℝ → ℝ} (h : Weighted p ((0 : ℝ → ℝ) * f) s) :
    ∀ x ∈ frontier Ω, s.ψ x = 0 := by
  rw [zero_mul] at h
  exact weighted_zero_boundary h

/-- Only the values of the extension on the closed fluid are tied to the stream. -/
structure ZeroLeg (Ω : Set Plane) where
  s : Switched.Stream
  harmonic : s.Harmonic Ω
  boundary : ∀ x ∈ frontier Ω, s.ψ x = 0
  Z : Plane → Plane
  agrees : EqOn Z (-Extension.field s.ψ) (closure Ω)
  lip : ∀ C, IsCompact C → ∃ M, LipschitzOnWith M (-Z) C
  duration : ℝ
  pos : 0 ≤ duration
  path : ℝ → Plane → Plane
  start : ∀ x, path 0 x = x
  curve : ∀ x t, HasDerivAt (fun r => path r x) (-Z (path t x)) t

theorem ZeroLeg.field_eq_zero (g : ZeroLeg Ω) (dom : Domain Ω Γ)
    {x : Plane} (hx : x ∈ closure Ω) : (-g.Z) x = 0 := by
  rw [Pi.neg_apply,g.agrees hx,Pi.neg_apply,neg_neg]
  exact Signed.zero_field dom g.s.smooth g.boundary g.harmonic hx

theorem ZeroLeg.path_eq (g : ZeroLeg Ω) (dom : Domain Ω Γ)
    {x : Plane} (hx : x ∈ closure Ω) {t : ℝ} (ht : 0 ≤ t) : g.path t x = x := by
  have hp : ContinuousOn (fun r => g.path r x) (Icc 0 t) :=
    fun r _ => (g.curve x r).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := g.lip _ (isCompact_Icc.image_of_continuousOn hp)
  have he : EqOn (fun r => g.path r x) (fun _ => x) (Icc 0 t) := by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => -g.Z)
      (s := fun _ => (fun r => g.path r x) '' Icc 0 t) (fun _ _ => hM)
      hp (fun r _ => (g.curve x r).hasDerivWithinAt)
      (fun _ hr => mem_image_of_mem _ (Ico_subset_Icc_self hr))
      continuousOn_const ?_ (fun _ _ => ⟨0,left_mem_Icc.mpr ht,g.start x⟩) (g.start x)
    intro r _
    rw [g.field_eq_zero dom hx]
    exact (hasDerivAt_const r x).hasDerivWithinAt
  exact he (right_mem_Icc.mpr ht)

/-- Apply the legs in backward order starting from the cut. -/
def zeroRun : List (ZeroLeg Ω) → Plane → Plane
  | [] => id
  | g :: P => zeroRun P ∘ g.path g.duration

theorem zeroRun_eq (dom : Domain Ω Γ) (P : List (ZeroLeg Ω)) {x : Plane}
    (hx : x ∈ closure Ω) : zeroRun P x = x := by
  induction P with
  | nil => rfl
  | cons g P ih =>
    change zeroRun P (g.path g.duration x) = x
    rw [g.path_eq dom hx g.pos]
    exact ih

end SingleControl.ClearanceBridge
