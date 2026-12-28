module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Rigid

/-! # Jointly smooth rotation and the transport identity -/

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

theorem phase_neg (t : ℝ) : phase (-t) = conj (phase t) := by
  apply mul_left_cancel₀ (show phase t ≠ 0 from norm_ne_zero_iff.mp (by rw [phase_norm]; norm_num))
  rw [← phase_sub,sub_self,phase_zero,unit_star (phase_norm _)]

theorem pivot_phase_smooth (q : ℂ) :
    ContDiff ℝ ∞ (fun w : ℝ × Plane => pivot q (phase w.1) w.2) := by
  simp only [pivot,spin_eq]
  exact contDiff_const.add ((χ).contDiff.comp ((phase_smooth.comp contDiff_fst).mul
    ((ℭ).contDiff.comp (contDiff_snd.sub contDiff_const))))

theorem inverse_phase_smooth (q : ℂ) :
    ContDiff ℝ ∞ (fun w : ℝ × Plane => pivot q (conj (phase w.1)) w.2) := by
  simp only [← phase_neg]
  exact (pivot_phase_smooth q).comp (contDiff_fst.neg.prodMk contDiff_snd)

theorem rotate_phase_smooth (hv : ContDiff ℝ ∞ v) (q : ℂ) :
    ContDiff ℝ ∞ (Function.uncurry (fun t => rotate q (phase t) v)) := by
  change ContDiff ℝ ∞ (fun w : ℝ × Plane => rotate q (phase w.1) v w.2)
  simp only [rotate,spin_eq]
  exact (χ).contDiff.comp ((phase_smooth.comp contDiff_fst).mul
    ((ℭ).contDiff.comp (hv.comp (inverse_phase_smooth q))))

def turningCurl (q : ℂ) (v : Plane → Plane) (t : ℝ) := planarCurl (rotate q (phase t) v)

theorem turningCurl_smooth (hv : ContDiff ℝ ∞ v) (q : ℂ) :
    ContDiff ℝ ∞ (Function.uncurry (turningCurl q v)) := by
  change ContDiff ℝ ∞ (fun w : ℝ × Plane => turningCurl q v w.1 w.2)
  simp only [turningCurl,curl_rotate hv (phase_norm _)]
  exact (planarCurl_contDiff hv).comp (inverse_phase_smooth q)

theorem forward_deriv (q : ℂ) (x : Plane) (t : ℝ) :
    HasDerivAt (fun s => pivot q (phase s) x) (J (pivot q (phase t) x - χ q)) t := by
  have h := travel_center 0 q (ℭ x) t
  simpa only [Shifts.center,zero_add,pivot_eq] using h

theorem backward_deriv (q : ℂ) (x : Plane) (t : ℝ) :
    HasDerivAt (fun s => pivot q (conj (phase s)) x)
      (-(spin (conj (phase t)) (J (x-χ q)))) t := by
  have h := HasDerivAt.comp_const_sub 0 t (forward_deriv q x (0-t))
  simp only [zero_sub,phase_neg] at h
  rw [spin_J,← show pivot q (conj (phase t)) x - χ q =
      spin (conj (phase t)) (x-χ q) by rw [pivot,add_sub_cancel_left]]
  exact h

/-- The rotated vorticity is transported by the unit rigid velocity. -/
theorem advection (hv : ContDiff ℝ ∞ v) (q : ℂ) (t : ℝ) (x : Plane) :
    dt (turningCurl q v) t x =
      -fderiv ℝ (turningCurl q v t) x (J (x-χ q)) := by
  have h₁ := dt_deriv (turningCurl_smooth hv q) t x
  have hd := ((planarCurl_contDiff hv).differentiable (by simp)
    (pivot q (conj (phase t)) x))
  have h₂ := hd.hasFDerivAt.comp_hasDerivAt t (backward_deriv q x t)
  rw [map_neg] at h₂
  have he (s : ℝ) : turningCurl q v s = planarCurl v ∘ pivot q (conj (phase s)) :=
    curl_rotate hv (phase_norm s) q
  simp only [he,Function.comp_apply] at h₁
  rw [he t,fderiv_comp _ hd (pivot_deriv ..).differentiableAt,(pivot_deriv ..).fderiv,
    ContinuousLinearMap.comp_apply]
  exact h₁.unique h₂

theorem Core.transport (hu : Core u q r 1) (hv : Supported (disk (χ q) r) v)
    (hr : 0 < r) (t : ℝ) (x : Plane) :
    dt (turningCurl q v) t x = -fderiv ℝ (turningCurl q v t) x (u x) := by
  rw [advection hv.smooth]
  by_cases hx : x ∈ disk (χ q) r
  · rw [hu.rigid hx]
  · have h : x ∉ tsupport (turningCurl q v t) :=
      fun he => hx ((hv.turn hr (phase_norm t)).inside (planarCurl_tsupport_subset _ he))
    rw [fderiv_of_notMem_tsupport ℝ h]
    rfl

end Planar.Interior.TwoDisk
