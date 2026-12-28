module
public import SingleControl.FoldRoom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transport of the Cartesian Laplacian and the normal derivative -/
@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Rigidity SingleControl.Separate SingleControl.Tied
open FlowAnalysis.PlanarHarmonic
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι}


variable {f g : Plane → ℝ} {x : Plane}

theorem Move.hessian (S : Move) (hf : ContDiff ℝ ∞ f) (x v w : Plane) :
    fderiv ℝ (fderiv ℝ (f ∘ S.act)) x v w =
      fderiv ℝ (fderiv ℝ f) (S.act x) (S.L v) (S.L w) := by
  have h : ContDiff ℝ ∞ (fun z => f (z + S.shift)) :=
    hf.comp (contDiff_id.add contDiff_const)
  have he := S.L.iteratedFDeriv_comp_right h x (i := 2) (by simp)
  rw [iteratedFDeriv_comp_add_right] at he
  change iteratedFDeriv ℝ 2 (f ∘ S.act) x = _ at he
  have hh := congrArg (fun A : Plane [×2]→L[ℝ] ℝ => A ![v,w]) he
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_two_apply] at hh
  exact hh

theorem Move.lap (S : Move) (hf : ContDiff ℝ ∞ f) (x : Plane) :
    coordinateLaplacian (f ∘ S.act) x = coordinateLaplacian f (S.act x) := by
  have he : f ∘ S.act = (f ∘ flipY S.e) ∘ S.R.act := funext fun y => congrArg f (S.eq y)
  rw [he, rigid_laplacian S.R (hf.comp (flipY S.e).contDiff), S.eq]
  let y := S.R.act x
  let L := flipY S.e
  have hh := L.iteratedFDeriv_comp_right hf y (i := 2) (by simp)
  change coordinateLaplacian (f ∘ L) y = coordinateLaplacian f (L y)
  let B := fderiv ℝ (fderiv ℝ f) (L y)
  simp only [coordinateLaplacian,hh,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply]
  have h₁ : L (1,0) = (1,0) := by simp [L,flip_apply]
  have h₂ : L (0,1) = S.e • ((0,1) : Plane) := by ext <;> simp [L,flip_apply]
  change B (L (1,0)) (L (1,0)) + B (L (0,1)) (L (0,1)) = B (1,0) (1,0) + B (0,1) (0,1)
  rw [h₁,h₂,map_smul,map_smul,smul_apply,smul_smul,
    show S.e * S.e = 1 by rcases S.sign with h|h <;> simp [h],one_smul]

theorem lap_scale (hf : ContDiff ℝ ∞ f) (a r : ℝ) (x : Plane) :
    coordinateLaplacian (fun z => a*f z + r) x = a * coordinateLaplacian f x := by
  have hc : fderiv ℝ (fun z => a*f z + r) = fderiv ℝ (a • f) := by
    funext z
    exact fderiv_add_const r
  have he : coordinateLaplacian (fun z => a*f z + r) x = coordinateLaplacian (a • f) x := by
    simp only [coordinateLaplacian,iteratedFDeriv_two_apply,hc]
  have h : ContDiffAt ℝ 2 f x := hf.contDiffAt.of_le (by simp)
  rw [he]
  simp only [coordinateLaplacian,iteratedFDeriv_const_smul_apply h,
    smul_apply,smul_eq_mul,mul_add]

theorem lap_sum (f : ι → Plane → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i)) (x : Plane) :
    coordinateLaplacian (∑ i, f i) x = ∑ i, coordinateLaplacian (f i) x := by
  have h (i) (_ : i ∈ Finset.univ) : ContDiffAt ℝ 2 (f i) x :=
    (hf i).contDiffAt.of_le (by simp)
  simp only [coordinateLaplacian,iteratedFDeriv_sum_apply h,
    sum_apply,Finset.sum_add_distrib]

theorem lap_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Plane) :
    coordinateLaplacian (f - g) x = coordinateLaplacian f x - coordinateLaplacian g x := by
  have h : ContDiffAt ℝ 2 f x := hf.contDiffAt.of_le (by simp)
  have k : ContDiffAt ℝ 2 g x := hg.contDiffAt.of_le (by simp)
  simp only [coordinateLaplacian,iteratedFDeriv_sub_apply h k,sub_apply]
  ring

end SingleControl.Fold

