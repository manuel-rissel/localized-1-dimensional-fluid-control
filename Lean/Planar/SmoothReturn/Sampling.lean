module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.SmoothReturn.Series

/-! # Realisation of each transported term by a smooth comparison motion -/

@[expose] public noncomputable section
namespace Planar.Interior.SmoothReturn
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage Shifts
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
local notation "μΩ" => volume.restrict Ω
variable {r t s S : ℝ} {x y z : Plane} {ρ g f : Plane → ℝ} {u v : Plane → Plane}
  {D A B : Set Plane} {dom : Domain Ω Γ}

variable {w ξ : ℝ → Plane → ℝ} {U : ℝ → Plane → Plane}
  {n : ℕ} {a b C : ℝ}

open SmoothFlow
variable {Z : VectorField (ℝ × Plane)} {Y : Motion Ω} {W : Data Ω}

namespace Run
variable (R : Run dom Y s S)

/-- Spatial cutoffs preserve the material derivative of a packet on a slice on
which both its support and the support of its material derivative are interior. -/
theorem sample_packet (P : Packet)
    (hp : ∀ t ∈ Icc s S, tsupport (P.f t) ⊆ R.K)
    (hm : ∀ t ∈ Icc s S, ∀ x, x ∉ R.K → material R.Z P t x = 0) :
    ∃ V : Motion Ω, ∀ t ∈ Icc s S, V.q t ∈ Passage.valid dom ∧ (V.q t).1 = P.atTime dom t ∧
      ⇑(V.r t + (V.q t).2.2.1 (Y.q t).1) =ᵐ[μΩ] material R.Z P t := by
  obtain ⟨χ,hχ,_,hi,he,_⟩ := smooth_restriction R.region dom.isOpen R.interior
    (contDiffOn_const (c := (1:ℝ)))
  let g (t : ℝ) := χ * P.f t
  have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
    (hχ.comp contDiff_snd).mul P.smooth
  have hs' : ∀ t, tsupport (g t) ⊆ Ω := fun _ => tsupport_mul_subset_left.trans hi
  refine ⟨sample dom hg hs',?_⟩
  intro t ht
  have eg : g t = P.f t := by
    funext x
    change χ x * P.f t x = _
    by_cases hx : x ∈ R.K
    · rw [he hx,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hp _ ht h)),mul_zero]
  refine ⟨sample_valid dom hg hs' t,Lp.ext ((sample_ae dom hg hs' t).trans
    ((EventuallyEq.of_eq eg).trans (value_ae dom (P.slice t).continuous).symm)),?_⟩
  refine (Lp.coeFn_add _ _).trans (((sample_dt dom hg hs' t).add
    (sample_advection dom hg hs' (R.velocity t (R.time ht)) t)).trans ?_)
  apply Eventually.of_forall
  intro x
  have ht' : dt g t x = χ x * dt P.f t x :=
    (dt_deriv hg t x).unique ((dt_deriv P.smooth t x).const_mul (χ x))
  change dt g t x + fderiv ℝ (g t) x (R.Z.value (t,x)).2 = _
  rw [ht',eg]
  unfold material
  by_cases hx : x ∈ R.K
  · rw [he hx,one_mul]
  · have hz := hm _ ht x hx
    have hd := fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport (P.f t) from
      fun h => hx (hp _ ht h))
    simp [material,hd] at hz
    rw [hz,mul_zero]

theorem first_motion :
    ∃ V : Motion Ω, ∀ t ∈ Icc s S, V.q t ∈ Passage.valid dom ∧
      (V.q t).1 = (R.term 0).atTime dom t ∧ V.r t + (V.q t).2.2.1 (Y.q t).1 = 0 := by
  have he (t : ℝ) : material R.Z (R.term 0) t = 0 :=
    funext (carry_material R.clock s R.smooth t)
  obtain ⟨V,hv⟩ := R.sample_packet _ (fun _ => R.support 0) (fun t _ x _ => congrFun (he t) x)
  refine ⟨V,fun t ht => ⟨(hv t ht).1,(hv t ht).2.1,Lp.ext ?_⟩⟩
  exact (hv t ht).2.2.trans ((EventuallyEq.of_eq (he t)).trans (Lp.coeFn_zero ..).symm)

theorem next_motion (n : ℕ) :
    ∃ V : Motion Ω, ∀ t ∈ Icc s S, V.q t ∈ Passage.valid dom ∧
      (V.q t).1 = (R.term (n+1)).atTime dom t ∧ V.r t + (V.q t).2.2.1 (Y.q t).1 =
        -((Y.q t).2.2.1 ((R.term n).atTime dom t)) := by
  let P := source dom R.weight R.G (R.term n)
  have he (t : ℝ) : material R.Z (R.term (n+1)) t = P.f t :=
    funext (duhamel_material R.clock s P t)
  have h (t : ℝ) (ht : t ∈ Icc s S) : tsupport (P.f t) ⊆ R.K :=
    (source_support dom R.weight R.G (R.term n) t).trans
      ((R.forcing _ (R.time ht)).trans R.subset)
  obtain ⟨V,hv⟩ := R.sample_packet _ (fun _ => R.support (n+1)) (fun t ht x hx => by
    rw [he]; exact image_eq_zero_of_notMem_tsupport (fun ha => hx (h _ ht ha)))
  refine ⟨V,fun t ht => ⟨(hv t ht).1,(hv t ht).2.1,?_⟩⟩
  have ht' := R.time ht
  have hi := R.forcing _ ht'
  rw [← source_eq dom R.weight R.G (R.term n) (R.valid t ht') (R.omega _ ht')
    (hi.trans (R.subset.trans R.interior)) (fun x hx => R.inside _ (hi hx))]
  apply Lp.ext
  refine (hv t ht).2.2.trans ?_
  rw [he]
  exact (value_ae dom (P.slice t).continuous).symm

end Run

end Planar.Interior.SmoothReturn
