module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.AdjointMean
public import ControlFoundations.AdjointCover
public import ControlFoundations.SmoothFamilyLocal
public import FlowAnalysis.Separation

/-!
# Tests for the adjoint transport identity

The action on a vector test F is L(P(F − b ∫ F)), with b a fixed
localized bump of mass one. In vorticity variables this is the pairing
of the derivative of the scalar distribution, after a fixed rotation
and subtraction of its local constant part. We keep the derivative
in weak form. Torus periodicity is built into the test space.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.AdjointTests
open Set FlowAnalysis TorusFourier TorusSobolev RealSmoothSobolev PhysicalMean
open PhysicalMeanZeroDensity PhysicalPhaseSpace LocalizedProjectedSpanning
open LocalTorusForcing AdjointMean

attribute [local irreducible] TorusSobolev.HasOrder
variable {ω : Set Torus} {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))}

def source (s : Source ω) : SmoothField :=
  ⟨input s,input_contDiff s,input_periodic s⟩

theorem source_mean (s : Source ω) : physicalMean (source s) = 0 :=
  (physicalMean_zero_iff 0 _ (smooth (source s)) (periodic _)).mpr (input_mean_zero 0 s)

theorem source_support (s : Source ω) :
    tsupport (quotient (source s) (smooth _) (periodic _)) ⊆ ω := by
  refine Subset.trans ?_ (input_tsupport_subset s)
  apply closure_mono
  intro q h
  obtain ⟨p,rfl⟩ := toTorus_surjective q
  intro he
  apply h
  change input s p = 0
  have h₀ := congrArg (fun v : FourierLeray.Coefficient => (v 0).re) he
  have h₁ := congrArg (fun v : FourierLeray.Coefficient => (v 1).re) he
  exact Prod.ext h₀ h₁

theorem source_velocity (s : Source ω) :
    lerayField (source s) = (⟨velocity s, velocity_contDiff s, velocity_periodic s⟩ : SmoothField) := by
  apply realize_injective 0
  rw [realize_lerayField]
  exact projection_input 0 s

theorem source_mem (hloc : SmoothFamily.LocalForcingAvailable m A ω) (s : Source ω) :
    realize m (lerayField (source s)) ∈ A := by
  rw [realize_lerayField]
  exact hloc _ (source_support s) (source_mean s)

/-- The action of every Sobolev annihilator on the same centered vector test. -/
def Vanishes (A : Submodule ℝ (Sobolev (m:ℝ))) (d : NormalizedLocalizedBump.Data ω)
    (F : SmoothField) : Prop :=
  ∀ L : Sobolev (m:ℝ) →L[ℝ] ℝ, (∀ y ∈ A, L y = 0) →
    L (realize m (lerayField (center d F))) = 0

theorem local_vanishes (hloc : SmoothFamily.LocalForcingAvailable m A ω)
    (d : NormalizedLocalizedBump.Data ω) (F : SmoothField)
    (hs : tsupport (quotient F (smooth _) (periodic _)) ⊆ ω) : Vanishes A d F := by
  intro L hL
  rw [realize_lerayField]
  exact hL _ (hloc _ (support_center d F hs) (mean_center d F))

theorem add_vanishes {d : NormalizedLocalizedBump.Data ω} {F G : SmoothField}
    (hF : Vanishes A d F) (hG : Vanishes A d G) : Vanishes A d (F + G) := by
  intro L hL
  rw [← centeredProjection_realize,map_add,map_add,map_add,
    centeredProjection_realize,centeredProjection_realize,hF L hL,hG L hL,add_zero]

theorem in_space (hA : IsClosed (A : Set (Sobolev (m:ℝ)))) {d : NormalizedLocalizedBump.Data ω}
    {F : SmoothField} (h : Vanishes A d F) : realize m (lerayField (center d F)) ∈ A :=
  (Separation.mem_iff_all_annihilators_vanish A hA _).mpr h

theorem global_directions (hA : IsClosed (A : Set (Sobolev (m:ℝ))))
    (ho : IsOpen ω) (hne : ω.Nonempty)
    (hloc : SmoothFamily.LocalForcingAvailable m A ω)
    (d : NormalizedLocalizedBump.Data ω)
    (step : ∀ (s : Source ω) (t : ℝ) (F : SmoothField), ∃ G : SmoothField,
      tsupport (quotient G (smooth G) (periodic G)) ⊆
        ProjectedFlowAccessibility.family s t '' tsupport (quotient F (smooth F) (periodic F)) ∧
        (Vanishes A d G → Vanishes A d F)) :
    SmoothFamily.LocalForcingAvailable m A univ := by
  have h := AdjointCover.globalization ho hne (Vanishes A d)
    (fun _ _ => add_vanishes) (local_vanishes hloc d) step
  intro F _ hmean
  have hm := in_space hA (h F)
  rwa [realize_lerayField,center_eq,hmean,map_zero,sub_zero] at hm

end ControlFoundations.AdjointTests
