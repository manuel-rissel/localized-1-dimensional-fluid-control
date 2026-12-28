module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.WallEvolution.Tangent

/-! # The bounded-domain Euler return property -/

@[expose] public noncomputable section
namespace Planar.Interior.WallEvolution
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage

variable {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s S t a ε δ : ℝ} {v z : X Ω}
variable {D : Data Ω} {V : ℝ → Plane → Plane} {g : ℝ → Plane → ℝ}
local notation "μ" => volume.restrict Ω

/-- A smooth forced Euler path. Membership in the generated space
is imposed on the two endpoints and the source only. -/
structure Driven (dom : Domain Ω Γ) (Y : Motion Ω) (D : Data Ω) (S : ℝ) : Prop where
  source : D ∈ valid dom
  euler : Euler dom Y D 0 S
  smooth : ∃ V : ℝ → Plane → Plane, ContDiff ℝ ∞ (Function.uncurry V) ∧
    ∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t)
  vorticity : ∃ g : ℝ → Plane → ℝ, ContDiff ℝ ∞ (Function.uncurry g) ∧
    ∃ A : Set Plane, IsCompact A ∧ A ⊆ Ω ∧
      ∀ t ∈ Icc 0 S, tsupport (g t) ⊆ A ∧ ⇑(Y.q t).1 =ᵐ[μ] g t

theorem Driven.rich (h : Driven dom Y D S) : Rich dom Y S := by
  obtain ⟨_,hv,hu⟩ := h.smooth
  exact WallFlow.rich dom hv (tangent h.euler hv hu) hu

/-- A way of making a path directly from a smooth solution in physical
coordinates, using the scalar curl of the constant force. -/
theorem classical_path (hd : D ∈ valid dom)
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (hi : ∀ t, tsupport (g t) ⊆ Ω)
    {A : Set Plane} (ha : IsCompact A) (hi' : A ⊆ Ω)
    (hs : ∀ t ∈ Icc 0 S, tsupport (g t) ⊆ A)
    (hv : ContDiff ℝ ∞ (Function.uncurry V))
    (hu : ∀ t ∈ Icc 0 S, Velocity dom ((sample dom hg hi).q t) (V t))
    (he : ∀ t ∈ Icc 0 S, (fun x => dt g t x + fderiv ℝ (g t) x (V t x)) =ᵐ[μ] D.1) :
    Driven dom (sample dom hg hi) D S := by
  refine ⟨hd,?_,⟨V,hv,hu⟩,g,hg,A,ha,hi',fun t ht => ⟨hs _ ht,sample_ae _ _ _ t⟩⟩
  intro t ht
  refine ⟨sample_valid _ _ _ _,eq_sub_iff_add_eq.mpr (Lp.ext ?_)⟩
  exact (Lp.coeFn_add _ _).trans (((sample_dt dom hg hi t).add
    (sample_advection dom hg hi (hu t ht) t)).trans (he _ ht))

def state (dom : Domain Ω Γ) (Q : Data Ω) : X Ω :=
  reconstruction dom.curl_bijective Q.1

/-- The Euler return rule in Definition 4.1(a) on a bounded domain. -/
def rule (dom : Domain Ω Γ) : Returns.Rule (X Ω) :=
  fun x y f U => ∃ S : ℝ, 0 < S ∧ ∃ (Y : Motion Ω) (D : Data Ω) (h : Driven dom Y D S)
      (s : ℝ) (hs : s ∈ Icc 0 S), x = state dom (Y.q 0) ∧ y = state dom (Y.q S) ∧
        f = state dom D ∧ U = evolution h.rich hs

def generated (dom : Domain Ω Γ) (H : Set (X Ω)) := Returns.generated (rule dom) H

variable {ι : Type} [Fintype ι] {w : ι → X Ω}

theorem stable (dom : Domain Ω Γ) (w : ι → X Ω) :
    Returns.Stable (rule dom) (Multiple.universal w) := by
  rintro _ _ _ _ ⟨_,hS,Y,D,h,s,hs,rfl,rfl,rfl,rfl⟩ h₀ h₁ hd v hv
  exact Multiple.transfer hS hs h.source hd h₀ h₁ h.euler h.rich hv (response h.rich hs v)

/-- Proposition 4.3. Every generated vector gives a direction available
simultaneously for all viscosity, forcing, start and parameter data. -/
theorem generated_available (dom : Domain Ω Γ)
    (hw : ∀ i, curl Ω (w i) ∈ TestSpace Ω) :
    generated dom (range w) ≤ Multiple.universal w := by
  apply Returns.minimal (Multiple.universal_closed w) _ (stable dom w)
  rintro _ ⟨i,rfl⟩
  exact Multiple.universal_mem i dom (hw i)

end Planar.Interior.WallEvolution
