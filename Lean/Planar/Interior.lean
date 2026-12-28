module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Jumps
public import Planar.TraceMoments
public import Planar.Returns
public import FlowAnalysis.Separation

/-!
# Interior theorem and the remaining return and moment arguments

The trace calculation and the classification on the wall are in
Planar.TraceMoments and Planar.WallMoments. The remaining hypotheses
concern the implementation of returns, the propagation of the four
moments and the analytic trace data. The target proposition is independent
of these hypotheses.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {Ω Γ ω : Set Plane} {c : Chart Ω Γ} {a : ℝ} {z : Plane}

/-- The final separation argument of the moment criterion for the curl range. The disk witness
kills the extra coefficient without imposing any condition on the target. -/
theorem eliminate_moment (E : Submodule ℝ (X Ω)) (hc : IsClosed (E : Set (X Ω)))
    (hm : MomentForm E)
    (hw : ∀ o, diskAt Ω o → ∃ w ∈ E, circulation w = 0 ∧ moment o w ≠ 0) :
    ∀ v : X Ω, circulation v = 0 → v ∈ E := by
  intro v hv
  apply (FlowAnalysis.Separation.mem_iff_all_annihilators_vanish E hc v).mpr
  intro L hL
  rcases hm L hL with ⟨d,h⟩ | ⟨o,ho,d,e,h⟩
  · rw [h,hv,mul_zero]
  · obtain ⟨w,hwe,hwc,hwn⟩ := hw o ho
    have h0 := hL w hwe
    rw [h w,hwc,mul_zero,zero_add] at h0
    have he := (mul_eq_zero.mp h0).resolve_right hwn
    rw [h v,hv,mul_zero,he,zero_mul,add_zero]

/-- If the return closure acts by translations on all previously attained
families, the classified annihilators suffice for the last jump. -/
theorem last_jumps_of_returns {ν T : ℝ} {u₀ : H Ω} {F : ℝ → H Ω}
    (w : X Ω) (hw : circulation w = 0) (R : Returns.Rule (X Ω))
    (hm : MomentForm (Returns.generated R {w}))
    (ht : ∀ o, diskAt Ω o → moment o w ≠ 0)
    (hp : ∀ b ∈ Ioo (T/2) T, ∀ (K : Type) [MetricSpace K] [CompactSpace K],
      ∃ A : Submodule ℝ (X Ω), IsClosed (A : Set (X Ω)) ∧ w ∈ A ∧
        Returns.Stable R A ∧ A ≤ directions (families K c ν b u₀ F (val Ω w))) :
    LastJumps c ν T u₀ F (val Ω w) := by
  have hi := Returns.contains R ({w} : Set (X Ω))
  have hgen := eliminate_moment _ (Returns.closed R {w}) hm
    (fun o ho => ⟨w,hi (mem_singleton w),hw,ht o ho⟩)
  intro b hb K _ _ v hv
  obtain ⟨A,hc,h₁,h₂,hle⟩ := hp b hb K
  exact hle (Returns.minimal hc (singleton_subset_iff.mpr h₁) h₂ (hgen v hv))

/-- Strong endpoint goal for the physical profile. The choice of chart
is immaterial for the two zero boundary traces. -/
def Controls (c : Chart Ω Γ) (W : H Ω) : Prop :=
  ∀ ν T : ℝ, 0 < ν → 0 < T →
    ∀ u₀ ∈ Solenoidal Ω, ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Icc 0 T)) →
    ∀ k : ℕ, ∀ L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k), ∀ v : X Ω, ∀ ε : ℝ, 0 < ε →
    ∃ α : ℝ → ℝ, Pulse T α ∧ ∃ y : X Ω,
      Endpoint c ν T u₀ (load F W α) (fun _ => 0) (fun _ => 0) (val Ω y) ∧
      ‖y-v‖ < ε ∧ L y = L v

/-- Target for Theorem 2.1 with all quantifiers and the profile (2.1).
This definition makes no assertion of inhabitance. -/
def InteriorStatement : Prop :=
  ∀ Ω Γ ω : Set Plane, Domain Ω Γ → ω ⊆ Ω → IsOpen ω → ω.Nonempty →
    ∀ z : Plane, ∀ a : ℝ, 0 < a → (∀ x, Profile.sq (x-z) < (3*a)^2 → x ∈ ω) →
    ∀ c : Chart Ω Γ, ∃ w : X Ω, (⇑(val Ω w) =ᵐ[volume.restrict Ω] Profile.W a z) ∧
      Controls c (val Ω w)

/-- Remaining inputs to the explicit-profile route. The same rule
relation is used for every viscosity, time, datum and observation. -/
def ReturnInputs (c : Chart Ω Γ) (w : X Ω) : Prop :=
  ∃ R : Returns.Rule (X Ω),
    Propagates (Returns.generated R {w}) ∧
    Nonempty (TraceData (Returns.generated R {w})) ∧
    ∀ ν T : ℝ, 0 < ν → 0 < T →
    ∀ u₀ ∈ Solenoidal Ω, ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Icc 0 T)) →
    ∀ b ∈ Ioo (T/2) T, ∀ (K : Type) [MetricSpace K] [CompactSpace K],
      ∃ A : Submodule ℝ (X Ω), IsClosed (A : Set (X Ω)) ∧ w ∈ A ∧
        Returns.Stable R A ∧ A ≤ directions (families K c ν b u₀ F (val Ω w))

/-- Theorem 2.1 reduced to the stated analytic and geometric inputs. -/
theorem interior_of_return_inputs
    (h : ∀ {Ω Γ ω : Set Plane}, Domain Ω Γ → ω ⊆ Ω → IsOpen ω → ω.Nonempty →
      ∀ z : Plane, ∀ a : ℝ, 0 < a → (∀ x, Profile.sq (x-z) < (3*a)^2 → x ∈ ω) →
      ∀ c : Chart Ω Γ, ∀ w : X Ω,
        (⇑(val Ω w) =ᵐ[volume.restrict Ω] Profile.W a z) → ReturnInputs c w) :
    InteriorStatement := by
  intro Ω Γ ω dom hsub ho hn z a ha hω c
  obtain ⟨w,hw,hcirc⟩ := Profile.jet dom hsub ha hω
  obtain ⟨R,hpol,⟨traces⟩,hp⟩ := h dom hsub ho hn z a ha hω c w hw
  have hm := moment_form_of_traces dom hpol traces
  refine ⟨w,hw,?_⟩
  intro ν T hν hT u₀ hx F hf k L v ε hε
  have hj := last_jumps_of_returns (c := c) (ν := ν) (T := T) (u₀ := u₀) (F := F)
    w hcirc R hm (fun o _ => (profile_moment_neg dom ha ((Profile.localized ha hω).trans hsub) hw o).ne)
    (hp ν T hν hT u₀ hx F hf)
  obtain ⟨y,⟨α,hα,hy⟩,he,hl⟩ :=
    control_of_last_jumps dom hν hT hx hf hj L v ε hε
  exact ⟨α,hα,y,hy,he,hl⟩

end Planar.Interior
