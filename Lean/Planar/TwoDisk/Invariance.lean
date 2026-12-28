module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Turns

/-! # Divergence, curl and steadiness under rigid rotations -/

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

theorem div_curl {D : Plane →L[ℝ] Plane} (h : HasFDerivAt u D x) :
    divergence u x = (D e₁).1 + (D e₂).2 ∧ planarCurl u x = (D e₁).2 - (D e₂).1 := by
  change fderiv ℝ (fun x => (u x).1) x e₁ + fderiv ℝ (fun x => (u x).2) x e₂ = _ ∧
    fderiv ℝ (fun x => (u x).2) x e₁ - fderiv ℝ (fun x => (u x).1) x e₂ = _
  rw [h.fst.fderiv,h.snd.fderiv]
  exact ⟨rfl,rfl⟩

theorem spin_matrix (h : ‖α‖ = 1) (D : Plane →L[ℝ] Plane) :
    let B := (spin α).comp (D.comp (spin (conj α)))
    (B e₁).1 + (B e₂).2 = (D e₁).1 + (D e₂).2 ∧
    (B e₁).2 - (B e₂).1 = (D e₁).2 - (D e₂).1 := by
  have hs : α.re * α.re + α.im * α.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,h,one_pow]
  dsimp only [ContinuousLinearMap.comp_apply]
  rw [clm_apply_coordinates D (spin (conj α) e₁),clm_apply_coordinates D (spin (conj α) e₂)]
  simp only [spin_coords,Complex.conj_re,Complex.conj_im,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  constructor
  · linear_combination ((D e₁).1 + (D e₂).2) * hs
  · linear_combination ((D e₁).2 - (D e₂).1) * hs

theorem rotated_derivatives (hu : ContDiff ℝ ∞ u) (h : ‖α‖ = 1) (q : ℂ) (x : Plane) :
    divergence (rotate q α u) x = divergence u (pivot q (conj α) x) ∧
    planarCurl (rotate q α u) x = planarCurl u (pivot q (conj α) x) := by
  have hv := (hu.differentiable (by simp) (pivot q (conj α) x)).hasFDerivAt
  have hr : HasFDerivAt (rotate q α u) ((spin α).comp
      ((fderiv ℝ u (pivot q (conj α) x)).comp (spin (conj α)))) x :=
    (spin α).hasFDerivAt.comp x (hv.comp x (pivot_deriv ..))
  rw [(div_curl hr).1,(div_curl hr).2,(div_curl hv).1,(div_curl hv).2]
  exact spin_matrix h _

theorem curl_rotate (hu : ContDiff ℝ ∞ u) (h : ‖α‖ = 1) (q : ℂ) :
    planarCurl (rotate q α u) = planarCurl u ∘ pivot q (conj α) :=
  funext fun x => (rotated_derivatives hu h q x).2

theorem Steady.rotate (hs : Steady u) (hu : ContDiff ℝ ∞ u) (h : ‖α‖ = 1) (q : ℂ) :
    Steady (rotate q α u) := by
  funext x
  rw [conv,curl_rotate hu h,fderiv_comp x ((planarCurl_contDiff hu).differentiable (by simp) _)
    (pivot_deriv ..).differentiableAt,(pivot_deriv ..).fderiv,
    ContinuousLinearMap.comp_apply,TwoDisk.rotate,spin_spin,mul_comm,unit_star h,spin_one]
  exact congrFun hs (pivot q (conj α) x)

theorem turn_dist (h : ‖α‖ = 1) (q y w : ℂ) : dist (τ q α y) (τ q α w) = dist y w := by
  rw [dist_eq_norm,dist_eq_norm,Rotations.turn,Rotations.turn,add_sub_add_left_eq_sub,← mul_sub,
    sub_sub_sub_cancel_right,norm_mul,h,one_mul]

theorem turn_mem (h : ‖α‖ = 1) (q : ℂ) (hr : 0 < r) (hx : x ∈ disk p r) :
    pivot q α x ∈ disk (pivot q α p) r := by
  rw [mem_disk hr,code_pivot,code_pivot,turn_dist h]
  exact (mem_disk hr).mp hx

theorem Supported.rotate (hu : Supported (disk p r) u) (hr : 0 < r) (q : ℂ) (h : ‖α‖ = 1) :
    Supported (disk (pivot q α p) r) (rotate q α u) where
  smooth := rotate_smooth hu.smooth _ _
  compact := rotate_compact hu.compact _ h
  inside := by
    intro x hx
    simpa only [pivot_inverse' h] using turn_mem h q hr (hu.inside (rotate_support hx))
  sol := fun x => (rotated_derivatives hu.smooth h q x).1.trans (hu.sol _)

theorem pivot_fix (q α : ℂ) : pivot q α (χ q) = χ q := by simp [pivot]
theorem pivot_origin (α : ℂ) (x : Plane) : pivot 0 α x = spin α x := by simp only [pivot,map_zero,sub_zero,zero_add]

theorem Supported.turn (hu : Supported (disk (χ q) r) u) (hr : 0 < r) (h : ‖α‖ = 1) :
    Supported (disk (χ q) r) (TwoDisk.rotate q α u) := by
  simpa only [pivot_fix] using hu.rotate hr q h

end Planar.Interior.TwoDisk
