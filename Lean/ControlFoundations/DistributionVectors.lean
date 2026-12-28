module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionCancelBasic
public import ControlFoundations.AdjointPush

/-!
# Vector tests for pullback of distributional one-forms

For an area-preserving planar flow, a quarter-turn conjugates inverse
transpose transport to the tangent pushforward. The identity is proved
from the spatial derivative of the flow, the group law and Liouville's
formula for the Jacobian. In particular the action on tests has no
Jacobian weight.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionVectors

open Set FlowAnalysis RealSmoothSobolev PhysicalPhaseSpace GlobalVectorCalculus
open PhysicalMean PeriodicForwardFlow PeriodicFlowVariational PeriodicFlowDerivative
open PeriodicFlowTorus PeriodicFlowJacobian FlowAccessibility
open DistributionCancel AdjointPush

abbrev Plane := ℝ × ℝ

theorem rotate_inv (X : SmoothField) : rotate (-rotate X) = X := rotate_neg_rotate X

theorem symplectic (A : Plane →L[ℝ] Plane) (w : Plane) :
    A (quarterTurn (transpose A w)) = planeDet (A (1,0)) (A (0,1)) • quarterTurn w := by
  rw [linearMap_apply_coordinates A (quarterTurn _)]
  apply Prod.ext <;> simp only [transpose,quarterTurn,planeDet,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem variational_turn (Z : Field) (hZ : ∀ x, PhysicalStress.divergence Z.value x = 0)
    (t : ℝ) (x w : Plane) :
    quarterTurn (transpose (variational Z (-t) (flow Z t x) : Plane →L[ℝ] Plane) w) =
      variational Z t x (quarterTurn w) := by
  let A := (variational Z t x : Plane →L[ℝ] Plane)
  let B := (variational Z (-t) (flow Z t x) : Plane →L[ℝ] Plane)
  have hinv : transpose A (transpose B w) = w := by
    rw [← transpose_comp]
    unfold A B
    rw [← variational_add,neg_add_cancel,variational_zero]
    simp [transpose]
  have h := symplectic A (transpose B w)
  have hdet : planeDet (A (1,0)) (A (0,1)) = 1 := jacobianDet_eq_one Z hZ t x
  rw [hinv,hdet,one_smul] at h
  exact h.symm

theorem transpose_sum (A : Plane →L[ℝ] Plane) (v w : Plane) :
    transpose A (v+w) = transpose A v + transpose A w := by
  apply Prod.ext <;> simp only [transpose,Prod.fst_add,Prod.snd_add] <;> ring

theorem transpose_smul (A : Plane →L[ℝ] Plane) (c : ℝ) (v : Plane) :
    transpose A (c • v) = c • transpose A v := by
  apply Prod.ext <;> simp only [transpose,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

def covectors (Y : SmoothField) (t : ℝ) : SmoothField →ₗ[ℝ] SmoothField where
  toFun := push Y t
  map_add' F G := by
    apply Subtype.ext
    funext x
    exact transpose_sum _ _ _
  map_smul' c F := by
    apply Subtype.ext
    funext x
    exact transpose_smul _ _ _

def vectors (Y : SmoothField) (t : ℝ) : SmoothField →ₗ[ℝ] SmoothField :=
  rotate.comp ((covectors Y t).comp (-rotate))

theorem vectors_eq (Y : SmoothField) (t : ℝ) (X : SmoothField) :
    vectors Y t X = rotate (push Y t (-rotate X)) := rfl

theorem vectors_rotate (Y : SmoothField) (t : ℝ) (F : SmoothField) :
    vectors Y t (rotate F) = rotate (push Y t F) := by
  rw [vectors_eq,rotate_rotate,neg_neg]

theorem vectors_zero (Y X : SmoothField) : vectors Y 0 X = X := by
  rw [vectors_eq,push_zero,rotate_inv]

theorem vectors_add (Y : SmoothField) (s t : ℝ) (X : SmoothField) :
    vectors Y (s+t) X = vectors Y s (vectors Y t X) := by
  rw [vectors_eq,vectors_eq Y t,vectors_rotate,push_add]

theorem vectors_neg_left (Y : SmoothField) (t : ℝ) (X : SmoothField) :
    vectors Y (-t) (vectors Y t X) = X := by
  rw [← vectors_add,neg_add_cancel,vectors_zero]

theorem vectors_neg_right (Y : SmoothField) (t : ℝ) (X : SmoothField) :
    vectors Y t (vectors Y (-t) X) = X := by
  rw [← vectors_add,add_neg_cancel,vectors_zero]

/-- The rotated transport coincides with the tangent pushforward. -/
theorem vectors_flow (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (t : ℝ) (X : SmoothField) (x : Plane) :
    (vectors Y t X : Plane → Plane) (flow (field Y) t x) =
      fderiv ℝ (flow (field Y) t) x ((X : Plane → Plane) x) := by
  rw [vectors_eq,rotate_apply, push_apply,flow_neg_left,
    (flow_hasFDerivAt_space _ _ _).fderiv,(flow_hasFDerivAt_space _ _ _).fderiv,
    variational_turn (field Y) hY]
  rw [← rotate_apply (-rotate X),rotate_inv]
  rfl

theorem vectors_tsupport (Y : SmoothField) (t : ℝ) (X : SmoothField) :
    tsupport (quotient (vectors Y t X) (smooth _) (periodic _)) =
      torusFlowHomeomorph (field Y) t '' tsupport (quotient X (smooth _) (periodic _)) := by
  have hs (F : SmoothField) : AdjointSpatial.support (rotate F) = AdjointSpatial.support F := by
    refine Subset.antisymm (support_rotate F) ?_
    have h := support_rotate (rotate F)
    rw [rotate_rotate] at h
    have hn : AdjointSpatial.support (-F) = AdjointSpatial.support F := by
      have he : (quotient (-F : SmoothField) (smooth _) (periodic _) : TorusFourier.Torus → Plane) =
          (fun p => -quotient F (smooth _) (periodic _) p) := by
        funext p
        obtain ⟨x,rfl⟩ := LocalTorusForcing.toTorus_surjective p
        rfl
      unfold AdjointSpatial.support
      rw [he]
      exact tsupport_neg _
    rwa [hn] at h
  change AdjointSpatial.support (vectors Y t X) =
    torusFlowHomeomorph (field Y) t '' AdjointSpatial.support X
  conv_lhs => rw [← rotate_inv X,vectors_rotate,hs]
  conv_rhs => rw [← rotate_inv X,hs]
  exact push_tsupport _ _ _

end ControlFoundations.DistributionVectors
