module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.AngularExample.Round

/-! # Angular momentum is independent of the centre of a circular vortex -/

@[expose] public noncomputable section
namespace Planar.Interior.AngularExample
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage Shifts TwoDisk
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
open Profile (atCentre angular coreCut)
open ControlFoundations.RadialCutoffs (χ_one χ_zero)
open WallEvolution
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm
local notation "μΩ" => volume.restrict Ω
variable {a b B R r σ : ℝ} {o x y z : Plane} {O : Set Plane}
  {g : ℝ → ℝ} {u v : Plane → Plane}

/-- The angular functional on compact smooth physical fields. -/
def momentum (o : Plane) (u : Plane → Plane) : ℝ :=
  -2 * ∫ x, angular o u x

theorem integrable (h : Supported O u) (o : Plane) : Integrable (angular o u) := by
  have hc : Continuous (angular o u) :=
    ((continuous_fst.sub continuous_const).mul h.smooth.continuous.snd).sub
      ((continuous_snd.sub continuous_const).mul h.smooth.continuous.fst)
  apply hc.integrable_of_hasCompactSupport
  exact HasCompactSupport.of_support_subset_isCompact (K := tsupport u) h.compact
    (fun x hx => by_contra fun he => hx (by
      change angular o u x = 0
      simp [angular,image_eq_zero_of_notMem_tsupport he]))

theorem momentum_add (hu : Supported O u) (hv : Supported O v) (o : Plane) :
    momentum o (u+v) = momentum o u + momentum o v := by
  have he (x) : angular o (u+v) x = angular o u x + angular o v x := by
    simp [angular]
    ring
  unfold momentum
  simp_rw [he]
  rw [integral_add (integrable hu _) (integrable hv _),mul_add]

theorem momentum_smul (a : ℝ) (u : Plane → Plane) (o : Plane) :
    momentum o (a • u) = a * momentum o u := by
  have he (x) : angular o (a • u) x = a * angular o u x := by
    simp [angular]
    ring
  unfold momentum
  simp_rw [he]
  rw [integral_const_mul,mul_left_comm]

theorem momentum_sub (hu : Supported O u) (hv : Supported O v) (o : Plane) :
    momentum o (u-v) = momentum o u - momentum o v := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ v,momentum_add hu (hv.smul _) o,momentum_smul,
    neg_one_mul,sub_eq_add_neg]

theorem radial_momentum (h : Supported O (atCentre g z)) (o : Plane) :
    momentum o (atCentre g z) = -(∫ x, 2 * g (Profile.sq x) * Profile.sq x) := by
  let f := angular o (atCentre g z)
  have hf : Integrable f := integrable h o
  let ρ := fun x : Plane => z+z-x
  have h₁ : Integrable (fun x => f (ρ x)) := hf.comp_sub_left _
  have he (x : Plane) : f x + f (ρ x) = 2 * g (Profile.sq (x-z)) * Profile.sq (x-z) := by
    have hs : Profile.sq (ρ x-z) = Profile.sq (x-z) := by
      rw [show ρ x-z = -(x-z) by unfold ρ; abel]
      simp only [Profile.sq,Prod.fst_neg,Prod.snd_neg,neg_sq]
    simp only [f,angular,atCentre,Profile.spin,← sub_eq_add_neg,hs]
    unfold ρ Profile.sq
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
    ring
  have ht := integral_sub_right_eq_self (μ := volume)
    (fun x : Plane => 2 * g (Profile.sq x) * Profile.sq x) z
  change -2 * (∫ x, f x) = _
  rw [← ht]
  simp_rw [← he]
  rw [integral_add hf h₁,show (∫ x, f (ρ x)) = ∫ x, f x from integral_sub_left_eq_self f volume (z+z)]
  ring

theorem core_negative (z o : Plane) (hb : 0 < b) (hB : b < B) :
    momentum o (atCentre (coreCut b B) z) < 0 := by
  have hp := Profile.single_moment z o (Profile.smooth_core hb hB)
    (fun _ => div_nonneg (FlowAnalysis.Cutoff.theta_nonneg _)
      (add_nonneg (FlowAnalysis.Cutoff.theta_nonneg _) (FlowAnalysis.Cutoff.theta_nonneg _)))
    (hb.trans hB) (core_off _ (hb.trans hB)) hb (by
      unfold coreCut
      rw [Real.sqrt_sq hb.le,χ_one hB le_rfl]
      norm_num)
  exact mul_neg_of_neg_of_pos (by norm_num) hp.2

theorem jet_moments (dom : Domain Ω Γ) (hu : Supported Ω u) {w : X Ω}
    (hw : ⇑(val Ω w) =ᵐ[μΩ] vectorEquiv ∘ u) :
    circulation w = 0 ∧ ∀ o, moment o w = momentum o u := by
  have hs : tsupport (vectorEquiv ∘ u) ⊆ tsupport u := by
    apply closure_mono
    exact fun x hx h => hx (by rw [Function.comp_apply,h,map_zero])
  have hd (x : Plane) : Spatial.divergence (vectorEquiv ∘ u) x = 0 := by
    rw [Spatial.divergence,Fin.sum_univ_two,(derivatives hu.smooth x).1,(derivatives hu.smooth x).2]
    exact hu.sol x
  have hc := hu.compact.of_isClosed_subset (isClosed_tsupport _) hs
  have hf := vectorEquiv.contDiff.comp hu.smooth
  obtain ⟨y,hy,h₀⟩ := compact_jet dom hf hc (hs.trans hu.inside) hd
  refine ⟨val_injective dom.isOpen (Lp.ext (hy.trans hw.symm)) ▸ h₀,?_⟩
  intro o
  rw [compact_moment dom o hf hc (hs.trans hu.inside) hd hw]
  simp [momentum,angular,vectorEquiv,vector]

end Planar.Interior.AngularExample
