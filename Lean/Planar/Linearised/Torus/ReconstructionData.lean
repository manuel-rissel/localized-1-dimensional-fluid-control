module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.ReconstructionTime
public import Planar.Linearised.Torus.ReconstructionLift

/-! # Exact correspondence of smooth scalar data and smooth Sobolev lifts -/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open Set MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space SmoothField ofSmooth)
open scoped ContDiff
set_option maxHeartbeats 500000

private def scalarField (f : C(Torus, ℝ)) (hf : ContDiff ℝ ∞ (scalarLift f)) : SmoothField :=
  ⟨fun x => (scalarLift f (period • x), 0),
    (hf.comp ((contDiff_const (c := period)).smul contDiff_id)).prodMk contDiff_const, by
      intro x n
      dsimp only [scalarLift]
      rw [smul_add, PeriodGeometry.smul_shift]
      exact congrArg (fun q => (f q, (0 : ℝ))) (PeriodGeometry.toTorus_shift period (period • x) n)⟩

private theorem scalarField_value (f : C(Torus, ℝ)) (hf : ContDiff ℝ ∞ (scalarLift f)) (m : ℕ) :
    scalar m (ofSmooth m (scalarField f hf)) = f.toLp 2 haar ℝ := by
  apply Lp.ext
  filter_upwards [scalar_ae m (ofSmooth m (scalarField f hf)),
    physical_ofSmooth_ae m (scalarField f hf) 0,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) haar f] with q hs hp hq
  have hr : toTorus (representative q) = q := by
    funext i
    fin_cases i <;> exact Quotient.out_eq _
  rw [hs, hp, hq]
  change f (toTorus (period • period⁻¹ • representative q)) = f q
  rw [smul_inv_smul₀ period_pos.ne', hr]

theorem scalar_smooth_iff (w : Scalar) :
    (∃ f : C(Torus, ℝ), (⇑f =ᵐ[haar] ⇑w) ∧ ContDiff ℝ ∞ (scalarLift f)) ↔
      ∀ m, MemHs m (encode w) := by
  refine ⟨?_, reconstruct_scalar w⟩
  rintro ⟨f, he, hf⟩ m
  have h : f.toLp 2 haar ℝ = w :=
    Lp.ext ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) haar f).trans he)
  rw [← h, ← scalarField_value f hf m]
  exact scalar_mem m _

variable {S : ℝ}

theorem scalar_lift_encode (hS : 0 ≤ S) (f : ℝ → C(Torus, ℝ))
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × Plane => scalarLift (f p.1) p.2) (Icc 0 S ×ˢ univ))
    (m : ℕ) :
    ∃ v : ℝ → Space m, ContDiffOn ℝ ∞ v (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, physical m (v t) = encode ((f t).toLp 2 haar ℝ) := by
  have hs (t : Time S) : ContDiff ℝ ∞ (scalarLift (f t)) := contDiffOn_univ.mp
    (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property, mem_univ _⟩))
  let F := fun t x => (scalarLift (f t) (period • x), (0 : ℝ))
  have hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Icc 0 S ×ˢ univ) :=
    (hf.comp (contDiff_fst.prodMk ((contDiff_const (c := period)).smul contDiff_snd)).contDiffOn
      (fun p hp => ⟨hp.1, mem_univ _⟩)).prodMk contDiffOn_const
  let D := fun t : Time S => scalarField (f t) (hs t)
  refine ⟨_, lift_joint hS F hF D (fun _ => rfl) m, fun t ht => ?_⟩
  rw [projIcc_of_mem hS ht]
  let a : Time S := ⟨t, ht⟩
  have he : scalar m (ofSmooth m (D a)) = (f t).toLp 2 haar ℝ := scalarField_value _ _ _
  rw [← he]
  symm
  apply encode_scalar
  apply Lp.ext
  filter_upwards [physical_ofSmooth_ae m (D a) 1, Lp.coeFn_zero ℂ 2 haar] with q hq hz
  rw [hq, hz]
  exact Complex.ofReal_zero

theorem scalar_lift_smooth (hS : 0 ≤ S) (f : ℝ → C(Torus, ℝ))
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × Plane => scalarLift (f p.1) p.2) (Icc 0 S ×ˢ univ))
    (m : ℕ) :
    ∃ v : ℝ → Space m, ContDiffOn ℝ ∞ v (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, scalar m (v t) = (f t).toLp 2 haar ℝ := by
  obtain ⟨v, h, hv⟩ := scalar_lift_encode hS f hf m
  exact ⟨v, h, fun t ht => scalar_encode m (hv t ht)⟩

theorem scalar_path_smooth_iff (hS : 0 ≤ S) (w : ℝ → Scalar) :
    (∃ f : ℝ → C(Torus, ℝ), (∀ t ∈ Icc 0 S, ⇑(f t) =ᵐ[haar] ⇑(w t)) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × Plane => scalarLift (f p.1) p.2) (Icc 0 S ×ˢ univ)) ↔
    ∀ m, ∃ v : ℝ → Space m, ContDiffOn ℝ ∞ v (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, scalar m (v t) = w t := by
  refine ⟨?_, reconstruct_smooth w⟩
  rintro ⟨f, he, hf⟩ m
  obtain ⟨v, hd, hv⟩ := scalar_lift_smooth hS f hf m
  refine ⟨v, hd, fun t ht => (hv t ht).trans ?_⟩
  exact Lp.ext ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) haar (f t)).trans (he t ht))

end Planar.Linearised.Periodic
