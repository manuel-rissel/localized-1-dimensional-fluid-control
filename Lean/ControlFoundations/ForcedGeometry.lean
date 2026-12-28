module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.FamilyTransport
public import ControlFoundations.SmoothFamilyTranslation
public import ControlFoundations.RotationEquations
public import ControlFoundations.RotationDistances
public import ControlFoundations.Localized
public import ControlFoundations.ForcedSpace

/-!
# Translation of the rules for available directions

Only the directions are translated. The prescribed velocity force and
the physical solution are kept in the original coordinates.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForcedGeometry

open Set FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalTranslatedControl PhysicalTranslation CoreTransportSobolev PhysicalQuadratic
open SmoothFamily (Motion LocalForcingAvailable)
open Profiles (profile composite_solenoidal composite_mean_zero)

attribute [local irreducible] TorusSobolev.HasOrder

variable {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))}

/-- The two operations used in the spatial construction. -/
structure Rules (A : Submodule ℝ (Sobolev (m:ℝ))) : Prop where
  closed : IsClosed (A : Set (Sobolev (m:ℝ)))
  mixed : ∀ u v : SmoothField, u ∈ solenoidalFields → v ∈ solenoidalFields →
    selfConvection m u (smooth _) (periodic _) = 0 →
    selfConvection m v (smooth _) (periodic _) = 0 →
    realize m u ∈ A → realize m v ∈ A →
    projectedMixed m u v (smooth _) (smooth _) (periodic _) (periodic _) ∈ A
  transport : ∀ (Y : SmoothField) (W : ℝ → SmoothField),
    Y ∈ solenoidalFields →
    (∀ n : ℕ, selfConvection n Y (smooth _) (periodic _) = 0) →
    (∀ n : ℕ, projectedMixed n Y (PhysicalAffineReference.laplacian Y)
      (smooth _) (smooth _) (periodic _) (periodic _) = 0) →
    realize m Y ∈ A → realize m (W 0) ∈ A →
    (∀ s ∈ Icc (0:ℝ) 1, W s ∈ solenoidalFields) →
    (∀ n : ℕ, ∀ s ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun t => realize n (W t))
        (-projectedMixed n Y (W s) (smooth _) (smooth _) (periodic _) (periodic _)) s) →
    PhysicalMean.physicalMean (W 1) = 0 → realize m (W 1) ∈ A

def pull (z : ℝ × ℝ) (A : Submodule ℝ (Sobolev (m:ℝ))) : Submodule ℝ (Sobolev (m:ℝ)) :=
  A.comap ((operator m z).restrictScalars ℝ).toLinearMap

theorem mem_pull (z : ℝ × ℝ) (u : SmoothField) :
    realize m u ∈ pull z A ↔ realize m (translate z u) ∈ A := by
  change operator m z (realize m u) ∈ A ↔ _
  rw [operator_realize]

theorem operator_mixed (n : ℕ) (z : ℝ × ℝ) (u v : SmoothField) :
    operator n z (projectedMixed n u v (smooth _) (smooth _) (periodic _) (periodic _)) =
      projectedMixed n (translate z u) (translate z v) (smooth _) (smooth _) (periodic _)
        (periodic _) := by
  have h (x y : SmoothField) :
      selfConvection n (x+y : SmoothField) (smooth _) (periodic _) =
      selfConvection n x (smooth _) (periodic _) +
      projectedMixed n x y (smooth _) (smooth _) (periodic _) (periodic _) +
      selfConvection n y (smooth _) (periodic _) :=
    selfConvection_add n x y (smooth _) (smooth _) (periodic _) (periodic _)
  have he := operator_selfConvection n z (u+v)
  rw [h, map_add, map_add, operator_selfConvection, operator_selfConvection, map_add, h] at he
  exact add_left_cancel (add_right_cancel he)

theorem translated_solenoidal (z : ℝ × ℝ) {u : SmoothField} (hu : u ∈ solenoidalFields) :
    translate z u ∈ solenoidalFields := by
  intro p
  rw [translate_divergence]
  exact hu _

theorem Rules.pullback (H : Rules A) (z : ℝ × ℝ) : Rules (pull z A) := by
  refine ⟨H.closed.preimage (operator m z).continuous,?_,?_⟩
  · intro u v hu hv su sv au av
    change operator m z _ ∈ A
    rw [operator_mixed]
    apply H.mixed _ _ (translated_solenoidal z hu) (translated_solenoidal z hv) _ _
      ((mem_pull z u).mp au) ((mem_pull z v).mp av)
    · rw [← operator_selfConvection,su,map_zero]
    · rw [← operator_selfConvection,sv,map_zero]
  · intro Y W hY hs hk ay aw hw hd hz
    rw [mem_pull]
    apply H.transport (translate z Y) (fun t => translate z (W t)) (translated_solenoidal z hY)
      _ _ ((mem_pull z Y).mp ay) ((mem_pull z (W 0)).mp aw)
      (fun s h => translated_solenoidal z (hw s h)) _ ((translate_mean _ _).trans hz)
    · intro n
      rw [← operator_selfConvection,hs,map_zero]
    · intro n
      have hl : PhysicalAffineReference.laplacian (translate z Y) =
          translate z (PhysicalAffineReference.laplacian Y) := laplacianField_translate z Y
      rw [hl,← operator_mixed,hk,map_zero]
    · intro n s h
      simpa only [map_neg,operator_realize,operator_mixed] using operator_hasDerivAt n z (hd n s h)

end ControlFoundations.ForcedGeometry
