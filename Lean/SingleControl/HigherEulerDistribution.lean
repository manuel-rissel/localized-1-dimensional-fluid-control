module
public import SingleControl.HigherEulerConverse
public import SingleControl.EnergySharp

/-! Smooth, compactly supported tests suffice, even for non-smooth data. -/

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

include hy in
theorem material_ae {φ : ℝ → Plane → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry φ))
    (hi : ∀ t, tsupport (φ t) ⊆ Ω) (t : I) :
    ⇑(material Y (sample dom hf hi) t) =ᵐ[μ]
      fun x => dt φ t x + fderiv ℝ (φ t) x (V t x) := by
  exact (Lp.coeFn_add _ _).trans
    ((sample_dt dom hf hi t).add (sample_advection dom hf hi (hy t t.property) t))

def Paired (Y : Motion Ω) (x : Scalar Ω) (g : ℝ → Scalar Ω)
    (s : I) (w : I → Scalar Ω) (P : Motion Ω) : Prop :=
  ∀ t : I, ⟪test P t,w t⟫_ℝ - ⟪test P s,x⟫_ℝ =
      (∫ r in (s:ℝ)..(t:ℝ), ⟪material Y P (A.flow.transport.clip r),w (A.flow.transport.clip r)⟫_ℝ) +
        ∫ r in (s:ℝ)..(t:ℝ), ⟪test P (A.flow.transport.clip r),net A.flow.transport A.N g w r⟫_ℝ

/-- Integrated distributional equation with the prescribed initial value.
The test is sampled in L², and the imposed time regularity is strong continuity. -/
def Distribution (Y : Motion Ω) (x : Scalar Ω) (g : ℝ → Scalar Ω)
    (s : I) (w : I → Scalar Ω) : Prop :=
  Continuous w ∧ ∀ φ : ℝ → Plane → ℝ, ∀ hf : ContDiff ℝ ∞ (Function.uncurry φ),
    ∀ hi : ∀ t, tsupport (φ t) ⊆ Ω, (∃ K ⊆ Ω, IsCompact K ∧ ∀ t ∈ Icc 0 S,
      tsupport (φ t) ⊆ K) → Paired A Y x g s w (sample dom hf hi)

theorem of_weak (h : Weak A Y x g s w) : Distribution A Y x g s w :=
  ⟨h.1,fun _ hf hi _ => h.2 _ fun r _ => sample_valid dom hf hi r⟩

include hv hy in
theorem on_carrier (hg : IntegrableOn g (Icc 0 S)) (hw : Continuous w)
    (he : Paired A Y x g s w P) (hP : Travels dom Y S P) (t : I) :
    ⟪test P t,w t⟫_ℝ = ⟪test P t,A.flow.transport.op t s x +
      (∫ r in (s:ℝ)..(t:ℝ), source A.flow.transport (net A.flow.transport A.N g w) t r)⟫_ℝ := by
  have eq := he t
  simp only [travelled_source hP,inner_zero_left,intervalIntegral.integral_zero,zero_add] at eq
  have hp (r : I) (v : Scalar Ω) :
      ⟪test P t,A.flow.transport.op t r v⟫_ℝ = ⟪test P r,v⟫_ℝ := by
    rw [← travelled_test A hv hy hP r t,transport_inner]
  rw [inner_add_right,hp,← inner_right
    (between_int (source_int A.flow.transport (net_int A.flow.transport A.N hg hw) t) s t)]
  simp only [source,hp]
  exact sub_eq_iff_eq_add'.mp eq

end SingleControl.HigherEuler
