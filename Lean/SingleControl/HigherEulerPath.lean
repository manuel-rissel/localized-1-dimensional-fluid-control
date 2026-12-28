module
public import SingleControl.HigherEulerSamples

/-! Bounded-domain H^m well-posedness for a smooth background path, with
a jointly continuous solution and one constant for all L¹ sources. -/

@[expose] public noncomputable section
namespace SingleControl.HigherEuler
open Set Filter MeasureTheory Planar.Linearised Planar.Linearised.Wall
open LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open scoped Topology Interval ContDiff InnerProductSpace
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
variable (A : Operators dom V S) (hv : ContDiff ℝ ∞ (Function.uncurry V))
local notation "I" => Time S
open Planar.Interior Planar.Interior.Passage
variable {Y P : Motion Ω} {s t b : Time S} {x : Scalar Ω}
  {g : ℝ → Scalar Ω} {w : Time S → Scalar Ω}
  (hy : ∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t))

open Planar Planar.Interior.WallEvolution WallFlow SmoothFlow
local notation "μ" => volume.restrict Ω

include hv hy in
theorem tangent_of_path (h : Energy.Path dom Y S) : Tangent dom S V := by
  intro t ht x hx
  obtain ⟨q,hq⟩ := h.admissible _ ht
  have hv' := hy _ ht
  rw [← hq] at hv'
  obtain ⟨f,hf⟩ := q.property
  obtain ⟨g,hg,hz,_,hg'⟩ := dom.smooth_stream hf.1 hf.2.2.2.symm
  have hvel : Extension.field g =ᵐ[μ] V t := by
    filter_upwards [hg',hv'] with y hy h
    rw [Function.comp_apply] at hy
    rw [SmoothTrace.field_eq,← hy]
    exact h
  have hf' := (Extension.field_smooth hg).continuous
  have hw := (smooth_slice hv t).continuous
  have e := (Measure.eqOn_open_of_ae_eq hvel dom.isOpen hf'.continuousOn
    hw.continuousOn).closure hf' hw hx.1
  rw [← e]
  exact stream_tangent dom hg hz x hx

theorem operators (h : Energy.Path dom Y S) (hS : 0 ≤ S) :
    ∃ V : ℝ → Plane → Plane, ContDiff ℝ ∞ (Function.uncurry V) ∧
      (∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t)) ∧ Nonempty (Operators dom V S) := by
  obtain ⟨V,hv,hy⟩ := h.smooth
  exact ⟨V,hv,hy,moving_operators dom hS hv (tangent_of_path hv hy h)
    fun r hr => (Energy.velocity_hodge (h.admissible r hr) (smooth_slice hv r) (hy r hr)).1⟩

def Forced (Y : Motion Ω) (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : State dom m) (g : ℝ → State dom m), IntegrableOn g (Icc 0 S) →
    ∃ W : C(I × I, State dom m),
      (∀ s, W (s,s) = x) ∧
      (∀ s, Distribution A Y (scalar dom m x) (fun r => scalar dom m (g r)) s
        (fun t => scalar dom m (W (s,t)))) ∧
      (∀ s t : I, s ≤ t → ‖W (s,t)‖ ≤ C * (‖x‖ + ∫ r in (s:ℝ)..(t:ℝ), ‖g r‖)) ∧
      ∀ s : I, ∀ w : I → Scalar Ω, Distribution A Y (scalar dom m x)
        (fun r => scalar dom m (g r)) s w → ∀ t, w t = scalar dom m (W (s,t))

include hv hy in
theorem forced_of_operators (h : Energy.Path dom Y S) (m : ℕ) : Forced A Y m := by
  refine ⟨Real.exp ((A.spatial m).bound * (A.correction hv m).bound * S) * (A.spatial m).bound,
    mul_nonneg (Real.exp_pos _).le (A.spatial m).nonneg,fun x g hg => ?_⟩
  have hi : IntegrableOn (fun r => scalar dom m (g r)) (Icc 0 S) :=
    (scalar dom m).integrable_comp hg
  refine ⟨solution A hv x hg,fun s => (solution_mild A hv x hg s).initial (A.spatial_laws m),
    fun s => of_weak A (weak_of_mild A hv hy hi (solution_scalar A hv x hg s)),
    estimate_Hm A hv x hg,fun s w hw => ?_⟩
  have hm := (distribution_iff A hv hy (tangent_of_path hv hy h) hi).mp hw
  exact congrFun (hm.unique (solution_scalar A hv x hg s))

theorem forced (h : Energy.Path dom Y S) (hS : 0 ≤ S) :
    ∃ V : ℝ → Plane → Plane, ContDiff ℝ ∞ (Function.uncurry V) ∧
      (∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t)) ∧
      ∃ A : Operators dom V S, ∀ m : ℕ, Forced A Y m := by
  obtain ⟨V,hv,hy,⟨A⟩⟩ := operators h hS
  exact ⟨V,hv,hy,A,forced_of_operators A hv hy h⟩

end SingleControl.HigherEuler
