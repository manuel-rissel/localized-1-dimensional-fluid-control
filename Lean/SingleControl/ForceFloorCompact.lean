module
public import SingleControl.ForceFloorEnergy
public import Boundary.StreamJet
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # The exact H¹ norm of a compactly supported vortical velocity -/

@[expose] public noncomputable section
namespace SingleControl.ForceFloor
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

open scoped ContDiff
local notation "μ" => volume.restrict Ω

theorem tangent {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) (hs : tsupport f ⊆ Ω) :
    turnField Ω (gradTest Ω f hf hk) ∈ Solenoidal Ω := by
  have h₂ : MemLp f 2 μ := hf.continuous.memLp_of_hasCompactSupport hk
  exact (gradient_zeroTrace f hf hk hs (h₂.toLp f) h₂.coeFn_toLp.symm).tangent

def proj (i : Fin 2) : Vec →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i

private theorem det_identity (u : Plane → Vec) (hu : ContDiff ℝ ∞ u) (x : Plane)
    (hd : divergence u x = 0) :
    let a := fderiv ℝ u x (axis 0)
    let b := fderiv ℝ u x (axis 1)
    ⟪a,a⟫_ℝ + ⟪b,b⟫_ℝ + 2 * ⟪gradient (proj 1 ∘ u) x, turn (gradient (proj 0 ∘ u) x)⟫_ℝ =
      ⟪a 1 - b 0, a 1 - b 0⟫_ℝ := by
  have he (i : Fin 2) : fderiv ℝ (proj i ∘ u) x = (proj i).comp (fderiv ℝ u x) :=
    ((proj i).hasFDerivAt.comp x (hu.differentiable (by simp) x).hasFDerivAt).fderiv
  simp [divergence, Fin.sum_univ_two,axis] at hd
  simp only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,turn_zero,turn_one,
    gradient_zero,gradient_one,he,ContinuousLinearMap.comp_apply]
  simp [proj,axis]
  nlinarith only [congrArg (fun t : ℝ => t^2) hd]

theorem compact_norm {u : Plane → Vec} (hu : ContDiff ℝ ∞ u)
    (hk : HasCompactSupport u) (hs : tsupport u ⊆ Ω)
    (hd : ∀ x, divergence u x = 0) (w : X Ω)
    (hw : ∀ i : Fin 2, ⇑(w.val i.succ) =ᵐ[μ] fun x => fderiv ℝ u x (axis i)) :
    ‖w‖^2 = ‖val Ω w‖^2 + ‖curl Ω w‖^2 := by
  let q (i : Fin 2) := proj i ∘ u
  have hq (i : Fin 2) : ContDiff ℝ ∞ (q i) := (proj i).contDiff.comp hu
  have hqk (i : Fin 2) : HasCompactSupport (q i) := hk.comp_left (map_zero (proj i))
  have hs₀ : tsupport (q 0) ⊆ Ω := (tsupport_comp_subset (map_zero (proj 0)) u).trans hs
  let A := gradTest Ω (q 1) (hq 1) (hqk 1)
  let B := gradTest Ω (q 0) (hq 0) (hqk 0)
  have hz : ⟪A,turnField Ω B⟫_ℝ = 0 :=
    tangent (hq 0) (hqk 0) hs₀ (q 1) (hq 1) (hqk 1)
  change ‖w.val‖^2 = ‖w.val 0‖^2 + ‖curl Ω w‖^2
  rw [norm_jet_sq,add_assoc]
  congr 1
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← add_zero (⟪w.val 1, w.val 1⟫_ℝ + _),
    ← mul_zero (2:ℝ), ← hz]
  simp only [L2.inner_def]
  rw [← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _),
    ← integral_const_mul,
    ← integral_add ((L2.integrable_inner _ _).fun_add (L2.integrable_inner _ _))
      ((L2.integrable_inner _ _).const_mul _)]
  apply integral_congr_ae
  have hc : ∀ᵐ x ∂μ, curl Ω w x = w.val 1 x 1 - w.val 2 x 0 := curlJet_ae Ω w.val
  filter_upwards [hc,hw 0, hw 1, gradTest_ae Ω _ (hq 1) (hqk 1),
    gradTest_ae Ω _ (hq 0) (hqk 0), turnField_ae B] with x hx h₁ h₂ ha hb ht
  change w.val 1 x = _ at h₁
  change w.val 2 x = _ at h₂
  change A x = _ at ha
  change B x = _ at hb
  rw [hx,h₁,h₂,ht,ha,hb]
  exact det_identity u hu x (hd x)

end SingleControl.ForceFloor
