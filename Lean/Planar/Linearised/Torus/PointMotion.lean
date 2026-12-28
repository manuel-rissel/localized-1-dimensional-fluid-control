module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.ReturnRule
public import Planar.Linearised.Torus.ClosedMotion
public import Planar.Linearised.Torus.ReconstructionLift

/-!
# Projected Euler equations on the closed slab

Differentiate a jointly smooth periodic path using the smooth clock.
Pointwise derivatives within the time interval give the same derivative
in each Sobolev order. No data outside the interval are prescribed.
-/

@[expose] public noncomputable section
namespace Planar.FourierControl

open Set FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space SmoothField ofSmooth smooth periodic ambient realize)
open GlobalBackgroundEvolution (timeDerivative hasDerivAt_timeDerivative)
open CoreTransportSobolev (planarSobolev_congr planarSobolev_smul)
open Planar.Linearised.Periodic
open scoped ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1100000

variable {S : ℝ} {Y E : ℝ → SmoothField}

theorem realize_within (hS : 0 < S)
    (hy : ContDiffOn ℝ ∞ (fun p : ℝ × Plane => (Y p.1).val p.2) (Icc 0 S ×ˢ univ))
    (hd : ∀ t ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun r => (Y r).val x) ((E t).val x)
      (Icc 0 S) t) (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun r => realize m (Y r)) (realize m (E t)) (Icc 0 S) t := by
  have he : ContDiffOn ℝ ∞ (fun p : ℝ × Plane => (E p.1).val p.2) (Icc 0 S ×ˢ univ) := by
    apply ((ContinuousLinearMap.apply ℝ Plane ((1,0) : ℝ × Plane)).contDiff.comp_contDiffOn
      (hy.fderivWithin ((uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ) (by simp : ∞ + 1 ≤ ∞))).congr
    rintro ⟨r,x⟩ hr
    exact (uniqueDiffOn_Icc hS r hr.1).eq_deriv _ (hd r hr.1 x)
      ((hy.differentiableOn (by simp) (r,x) hr).hasFDerivWithinAt.comp_hasDerivWithinAt
        (f := fun u => (u,x)) r
        (((hasDerivAt_id' r).prodMk (hasDerivAt_const r x)).hasDerivWithinAt)
        (show MapsTo (fun u => (u,x)) (Icc 0 S) (Icc 0 S ×ˢ univ) from
          fun _ hu => ⟨hu,mem_univ _⟩))
  have hc : ContinuousOn (fun r => ofSmooth m (E r)) (Icc 0 S) := by
    apply (lift_joint hS.le (fun r => (E r).val) he (fun r => E r) (fun _ => rfl) m).continuousOn.congr
    intro r hr
    dsimp only
    rw [projIcc_of_mem hS.le hr]
  let W := fun r (_ : Space m) => ofSmooth m (E r)
  have hw : ContinuousOn (Function.uncurry W) (Icc 0 S ×ˢ univ) :=
    hc.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  let B := fun r => (Y (Clock.σ S r)).val
  let z := fun r => ofSmooth m (Y (Clock.σ S r))
  have hb : ContDiff ℝ ∞ (Function.uncurry B) :=
    contDiffOn_univ.mp (hy.comp (((Clock.smooth S).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun p _ => ⟨Clock.mem hS.le p.1,mem_univ _⟩))
  have hz (r : ℝ) : HasDerivAt z (deriv (Clock.σ S) r • W (Clock.σ S r) (z r)) r := by
    have hi : timeDerivative B r = fun x => deriv (Clock.σ S) r • (E (Clock.σ S r)).val x := by
      funext x
      apply (hasDerivAt_timeDerivative B hb r x).unique
      exact (hd _ (Clock.mem hS.le r) x).scomp_hasDerivAt r
        (((Clock.smooth S).differentiable (by simp) r).hasDerivAt) (Clock.mem hS.le)
    apply FlowSobolevGenerator.hasDerivAt_of_ambient
    unfold W
    rw [(ambient m).map_smul,RealSmoothSobolev.ambient_ofSmooth,
      RealSmoothSobolev.realize_apply,← planarSobolev_smul]
    convert SmoothSobolevFamily.hasDerivAt_planarSobolev m B hb (fun r => periodic _) r using 1
    · rfl
    exact planarSobolev_congr m _ _ _ _ _ _ hi.symm
  have hh := (ambient m).hasFDerivAt.comp_hasDerivWithinAt t (Clock.transfer hw hz ht)
  simp only [Function.comp_def,W,z,RealSmoothSobolev.ambient_ofSmooth] at hh
  exact hh.congr (fun r hr => by rw [Clock.right_inv hr]) (by rw [Clock.right_inv ht])

open ControlFoundations.PhysicalObservations (representativeField lift_representativeField)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open PhysicalControlReachability (rhs)

variable {F : SmoothField}

/-- The projected Euler equation as an equality of smooth fields at
each point, using the time derivative within the closed interval. -/
structure SlabMotion (S : ℝ) (Y : ℝ → SmoothField) (F : SmoothField) : Prop where
  sol : ∀ t ∈ Icc 0 S, Y t ∈ solenoidalFields
  joint : ContDiffOn ℝ ∞ (fun p : ℝ × Plane => (Y p.1).val p.2) (Icc 0 S ×ˢ univ)
  equation : ∀ t ∈ Icc 0 S, ∀ x,
    HasDerivWithinAt (fun r => (Y r).val x) ((F - B (Y t)).val x) (Icc 0 S) t

private theorem realize_force (hf : F ∈ solenoidalFields) (m : ℕ) (u : SmoothField) :
    realize m (F - B u) = rhs m 0 u F := by
  rw [map_sub,realize_B,rhs,PhysicalPhaseSpace.projection_realize m _ hf,zero_smul,sub_zero]

theorem SlabMotion.closed (h : SlabMotion S Y F) (hS : 0 < S) (hf : F ∈ solenoidalFields) :
    ClosedMotion 0 S Y (fun _ => F) := by
  refine ⟨h.sol,?_⟩
  intro m t ht
  rw [← realize_force hf]
  exact realize_within (E := fun r => F - B (Y r)) hS h.joint h.equation m t ht

private theorem slab_of_motion (h : Motion 0 S Y (fun _ => F)) (hf : F ∈ solenoidalFields) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Plane => (Y p.1).val p.2) (Icc 0 S ×ˢ univ) := by
  have hy := Return.path (TorusCriterion.driven hf h)
  apply ((contDiffOn_const (c := period⁻¹)).smul
    (hy.comp (contDiff_fst.prodMk
      ((contDiff_const (c := period)).fun_smul contDiff_snd)).contDiffOn
        (fun _ hp => ⟨hp.1,mem_univ _⟩))).congr
  intro p _
  change (Y p.1).val p.2 = period⁻¹ • lift (representativeField (Y p.1)) (period • p.2)
  rw [lift_representativeField,PeriodGeometry.rescale_apply,inv_smul_smul₀ period_pos.ne',
    inv_smul_smul₀ period_pos.ne']

private theorem point_rate (hS : 0 < S)
    (hy : ContDiffOn ℝ ∞ (fun p : ℝ × Plane => (Y p.1).val p.2) (Icc 0 S ×ˢ univ)) :
    ∃ D : ℝ → SmoothField, ∀ t ∈ Icc 0 S, ∀ x,
      HasDerivWithinAt (fun r => (Y r).val x) ((D t).val x) (Icc 0 S) t := by
  let P := fun p : ℝ × Plane => (Y p.1).val p.2
  let G := fun r x => fderivWithin ℝ P (Icc 0 S ×ˢ univ) (r,x) (1,0)
  have hg : ContDiffOn ℝ ∞ (Function.uncurry G) (Icc 0 S ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ Plane ((1,0) : ℝ × Plane)).contDiff.comp_contDiffOn
      (hy.fderivWithin ((uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ) (by simp))
  have hd (t : ℝ) (ht : t ∈ Icc 0 S) (x : Plane) :
      HasDerivWithinAt (fun r => (Y r).val x) (G t x) (Icc 0 S) t :=
    (hy.differentiableOn (by simp) (t,x) ⟨ht,mem_univ _⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
      (f := fun r => (r,x)) t
      (((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt)
      (show MapsTo (fun r => (r,x)) (Icc 0 S) (Icc 0 S ×ˢ univ) from fun _ hr => ⟨hr,mem_univ _⟩)
  have hp (t : Planar.Linearised.Time S) (x : Plane) (n) : G t (x + Periodization.shift 1 n) = G t x := by
    exact (uniqueDiffOn_Icc hS t t.property).eq_deriv _ (hd t t.property _)
      ((hd t t.property x).congr (fun r _ => periodic _ _ _) (periodic _ _ _))
  have hsl (t : Planar.Linearised.Time S) : ContDiff ℝ ∞ (G t) := contDiffOn_univ.mp
    (hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property,mem_univ _⟩))
  let D : Planar.Linearised.Time S → SmoothField := fun t => ⟨G t,hsl t,hp t⟩
  refine ⟨fun t => D (projIcc 0 S hS.le t),?_⟩
  intro t ht x
  dsimp only
  rw [projIcc_of_mem hS.le ht]
  exact hd t ht x

theorem closed_iff_slab (hS : 0 < S) (hf : F ∈ solenoidalFields) :
    ClosedMotion 0 S Y (fun _ => F) ↔ SlabMotion S Y F := by
  refine ⟨fun h => ?_,fun h => h.closed hS hf⟩
  obtain ⟨Z,hz,he⟩ := h.extend hS
  have hy : ContDiffOn ℝ ∞ (fun p : ℝ × Plane => (Y p.1).val p.2) (Icc 0 S ×ˢ univ) := by
    apply (slab_of_motion hz hf).congr
    intro p hp
    rw [he hp.1]
  obtain ⟨D,hD⟩ := point_rate hS hy
  refine ⟨h.sol,hy,?_⟩
  intro t ht x
  have heq : D t = F - B (Y t) := by
    apply RealSmoothSobolev.realize_injective 0
    rw [realize_force hf]
    exact (uniqueDiffOn_Icc hS t ht).eq_deriv _
      (realize_within (E := D) hS hy hD 0 t ht) (h.deriv 0 t ht)
  rw [← heq]
  exact hD t ht x

/-- Definition 4.1 using joint smoothness and the pointwise equation. -/
def SlabReturns (A : Submodule ℝ H1) : Prop :=
  ∀ S : ℝ, 0 < S → ∀ (D : SmoothField) (Y : ℝ → SmoothField),
  D ∈ solenoidalFields → physicalMean D = 0 →
  SlabMotion S Y D → (∀ t ∈ Icc (0:ℝ) S, physicalMean (Y t) = 0) →
  realize 1 (Y 0) ∈ A → realize 1 (Y S) ∈ A → realize 1 D ∈ A →
  ∀ s ∈ Icc (0:ℝ) S, ∀ x y, propagates Y s S x y → x ∈ A → y ∈ A

theorem returns_iff_slab (A : Submodule ℝ H1) : Returns A ↔ SlabReturns A := by
  rw [returns_iff_closed]
  constructor
  · intro h T hT D Z hd hm hz
    exact h T hT D Z hd hm (hz.closed hT hd)
  · intro h T hT D Z hd hm hz
    exact h T hT D Z hd hm ((closed_iff_slab hT hd).mp hz)

theorem slab_iff_physical (A : Submodule ℝ H1) :
    SlabReturns A ↔ Return.PhysicalReturns A :=
  (returns_iff_slab A).symm.trans (Return.returns_iff A)

end Planar.FourierControl
