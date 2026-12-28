module
public import SingleControl.HigherEulerEnergy
public import SingleControl.HigherEulerSupport

/-! The linearized Euler equation on a bounded domain. Sobolev vorticity,
velocity in H¹, the energy extension and the response graph all use the
same physical flow and correction. -/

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

open Energy (gradientOperator)

include hv hy in
theorem terminal (h : Energy.Path dom Y S) {F : Kernel S (Solenoidal Ω)}
    (he : Agrees A F) (T : I) (ht : (T:ℝ) = S) (s : I) :
    F.op T s = Energy.propagator h s.property := by
  apply ContinuousLinearMap.ext
  intro x
  refine congrFun ((Energy.dense_energy dom).equalizer
    (F.op T s).continuous (Energy.propagator h s.property).continuous ?_) x
  funext v
  change F.op T s (energy Ω v) = Energy.propagator h s.property (energy Ω v)
  rw [he,Energy.agreement]
  have hc : s ≤ T := show (s:ℝ) ≤ (T:ℝ) by rw [ht]; exact s.property.2
  have hr := forward_response A hv hy h s T hc v
  have hr' : Response dom Y s S v (velocity dom A.flow A.N T s v) :=
    Eq.mp (congrArg (fun r => Response dom Y s r v (velocity dom A.flow A.N T s v)) ht) hr
  exact congrArg (energy Ω) (WallEvolution.unique s.property hr' (response h.rich s.property v))

theorem linearized_euler (h : Energy.Path dom Y S) (hS : 0 ≤ S) :
    ∃ (V : ℝ → Plane → Plane) (A : Operators dom V S) (F : Kernel S (Solenoidal Ω))
      (M : ℝ → ℝ), ContDiff ℝ ∞ (Function.uncurry V) ∧
      (∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t)) ∧
      (∀ m : ℕ, Forced A Y m) ∧
      Continuous M ∧ (∀ t, IsLeast {a : ℝ | 0 ≤ a ∧
        ∀ x ∈ closure Ω, ‖gradientOperator (V t) x‖ ≤ a} (M t)) ∧
      Agrees A F ∧ F.Transport ∧
      (∀ t s x, ‖F.op t s x‖ ≤ growth M s t * ‖x‖) ∧
      (∀ s : I, F.op ⟨S,right_mem_Icc.mpr hS⟩ s = Energy.propagator h s.property) ∧
      (∀ t s : I, s ≤ t → ∀ v, Response dom Y s t v (velocity dom A.flow A.N t s v)) ∧
      (∀ x s t, (∫ y in Ω, A.solution x 0 (s,t) y) = ∫ y in Ω, x y) ∧
      ∀ B : Set Plane, IsCompact B → B ⊆ Ω → (∀ r : I, Supported B (Y.q r).1) →
        IsCompact (⋃ t, tube A B t) ∧ (⋃ t, tube A B t) ⊆ Ω ∧
        ∀ x g s w, Supported B x → IntegrableOn g (Icc 0 S) →
          (∀ᵐ r ∂volume.restrict (Icc 0 S), Supported B (g r)) →
          Distribution A Y x g s w → ∀ t, Supported (tube A B t) (w t) := by
  obtain ⟨V,hv,hy,⟨A⟩⟩ := operators h hS
  obtain ⟨M,hM,hg⟩ := Energy.gradient_supremum dom hv
  have hm : Energy.Majorant dom Y S M := fun t ht _ hZ =>
    Energy.mixed_energy (h.admissible t ht) hZ (smooth_slice hv t) (hy t ht)
      fun x hx => (hg t).1.2 _ (subset_closure hx)
  obtain ⟨F,he,ht,hb⟩ := family A hv hy h hM (fun t => (hg t).1.1) hm
  refine ⟨V,A,F,M,hv,hy,forced_of_operators A hv hy h,hM,hg,he,ht,hb,
    terminal A hv hy h he _ rfl,fun t s => forward_response A hv hy h s t,A.integral hv,?_⟩
  intro B hc hi hB
  exact ⟨(tube_compact A hc hi).1,(tube_compact A hc hi).2,fun _ _ _ _ =>
    tube_support A hv hy h hc hB⟩

end SingleControl.HigherEuler
