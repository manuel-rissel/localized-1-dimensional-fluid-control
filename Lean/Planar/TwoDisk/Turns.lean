module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Transport
public import Planar.InteriorProof.RotatingCentres

/-! # Rotation of points, vectors and supports -/

@[expose] public noncomputable section
namespace Planar.Interior.TwoDisk
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts Moments Metric
open FlowAnalysis.PhysicalStress (divergence clm_apply_coordinates)
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
variable {u v : Plane → Plane} {f g : Plane → ℝ} {c p z : Plane} {r b ρ R L : ℝ}
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)
open FlowAnalysis.GlobalVectorCalculus (planarCurl_contDiff planarCurl_tsupport_subset)
variable {O B : Set Plane} {a t s : ℝ}

open Passage
open scoped ComplexConjugate Real
variable {q d α β y w : ℂ} {x : Plane}
local notation "τ" => Planar.Rotations.turn

/-- Vector and base-point actions of a complex unit. -/
def spin (α : ℂ) : Plane →L[ℝ] Plane :=
  (χ).toContinuousLinearMap.comp (α • (ℭ).toContinuousLinearMap)

theorem spin_eq (α : ℂ) (x : Plane) : spin α x = χ (α * ℭ x) := rfl

theorem spin_coords (α : ℂ) (x : Plane) :
    spin α x = (α.re*x.1 - α.im*x.2,α.re*x.2 + α.im*x.1) := by
  simp [spin_eq,Complex.equivRealProdCLM_apply,Complex.equivRealProdCLM_symm_apply]

def pivot (q α : ℂ) (x : Plane) : Plane := χ q + spin α (x - χ q)

theorem pivot_eq (q α : ℂ) (x : Plane) : pivot q α x = χ (τ q α (ℭ x)) := by
  simp only [pivot,spin_eq,map_sub,ContinuousLinearEquiv.symm_apply_apply,
    Rotations.turn,map_add,mul_sub]

theorem code_pivot (q α : ℂ) (x : Plane) : ℭ (pivot q α x) = τ q α (ℭ x) := by
  rw [pivot_eq,ContinuousLinearEquiv.symm_apply_apply]

theorem spin_spin (α β : ℂ) (x : Plane) : spin α (spin β x) = spin (α*β) x := by
  rw [spin_eq,spin_eq,spin_eq,ContinuousLinearEquiv.symm_apply_apply,mul_assoc]

theorem unit_star (h : ‖α‖ = 1) : α * conj α = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h,one_pow,Complex.ofReal_one]

theorem spin_one (x : Plane) : spin 1 x = x := by simp [spin_eq]
theorem pivot_one (q : ℂ) (x : Plane) : pivot q 1 x = x := by simp [pivot,spin_one]

theorem pivot_mul (q α β : ℂ) (x : Plane) :
    pivot q α (pivot q β x) = pivot q (α*β) x := by
  simp only [pivot,add_sub_cancel_left,spin_spin]

theorem pivot_inverse (h : ‖α‖ = 1) (q : ℂ) (x : Plane) :
    pivot q (conj α) (pivot q α x) = x := by
  rw [pivot_mul,mul_comm,unit_star h,pivot_one]

theorem pivot_inverse' (h : ‖α‖ = 1) (q : ℂ) (x : Plane) :
    pivot q α (pivot q (conj α) x) = x := by
  rw [pivot_mul,unit_star h,pivot_one]

theorem pivot_deriv (q α : ℂ) (x : Plane) : HasFDerivAt (pivot q α) (spin α) x := by
  exact (((spin α).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (χ q))).const_add (χ q))

theorem pivot_smooth (q α : ℂ) : ContDiff ℝ ∞ (pivot q α) :=
  contDiff_const.add ((spin α).contDiff.comp (contDiff_id.sub contDiff_const))

def pivotHomeo (q : ℂ) (h : ‖α‖ = 1) : Plane ≃ₜ Plane where
  toFun := pivot q α
  invFun := pivot q (conj α)
  left_inv := pivot_inverse h _
  right_inv := pivot_inverse' h _
  continuous_toFun := (pivot_smooth ..).continuous
  continuous_invFun := (pivot_smooth ..).continuous

/-- Pushforward under the rotation centred at `q`. -/
def rotate (q α : ℂ) (u : Plane → Plane) (x : Plane) :=
  spin α (u (pivot q (conj α) x))

theorem rotate_at (h : ‖α‖ = 1) (u : Plane → Plane) (q : ℂ) (x : Plane) :
    rotate q α u (pivot q α x) = spin α (u x) := by rw [rotate,pivot_inverse h]

theorem rotate_one (q : ℂ) (u : Plane → Plane) : rotate q 1 u = u := by
  funext x
  simp [rotate,pivot_one,spin_one]

theorem rotate_mul (q α β : ℂ) (u : Plane → Plane) :
    rotate q α (rotate q β u) = rotate q (α*β) u := by
  funext x
  simp only [rotate,spin_spin,pivot_mul,map_mul,mul_comm (conj β) (conj α)]

theorem rotate_add (q α : ℂ) (u v : Plane → Plane) :
    rotate q α (u+v) = rotate q α u + rotate q α v := by funext; simp [rotate]

theorem rotate_smul (q α : ℂ) (a : ℝ) (u : Plane → Plane) :
    rotate q α (a • u) = a • rotate q α u := by funext; simp [rotate]

theorem rotate_neg (q α : ℂ) (u : Plane → Plane) :
    rotate q α (-u) = -rotate q α u := by funext; simp [rotate]

theorem rotate_smooth (hu : ContDiff ℝ ∞ u) (q α : ℂ) :
    ContDiff ℝ ∞ (rotate q α u) :=
  (spin α).contDiff.comp (hu.comp (pivot_smooth ..))

theorem rotate_compact (hu : HasCompactSupport u) (q : ℂ) (h : ‖α‖ = 1) :
    HasCompactSupport (rotate q α u) :=
  (hu.comp_homeomorph (pivotHomeo q h).symm).comp_left (map_zero (spin α))

theorem rotate_support (hx : x ∈ tsupport (rotate q α u)) :
    pivot q (conj α) x ∈ tsupport u := by
  apply tsupport_comp_subset_preimage u (pivot_smooth q (conj α)).continuous
  refine closure_mono ?_ hx
  intro y hy he
  exact hy (by rw [rotate,show u (pivot q (conj α) y) = 0 from he,map_zero])

theorem rotate_retreat (h : ‖α‖ = 1) (hx : pivot q α x ∈ tsupport (rotate q α u)) :
    x ∈ tsupport u := by
  simpa only [pivot_inverse h] using rotate_support hx

end Planar.Interior.TwoDisk
