module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.ReconstructionData
public import Planar.Linearised.Torus.Biot

/-! # Smooth velocity reconstruction from the smooth scalar evolution

We lift each component to scalar Sobolev coordinates by a constant
matrix. The order gain of the physical Biot–Savart map then gives joint
smoothness of its actual velocity representative on the closed slab.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open Set MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space SmoothField ofSmooth ofSmooth_dense)
open SobolevPullbackOperator (smoothOperator operator_ofSmooth)
open Planar.Extras.TorusCurl (K)
open scoped ContDiff
set_option maxHeartbeats 600000

private def componentData (i : Fin 2) : SobolevWeightedPullback.Data :=
  let P : Fin 2 → Plane →L[ℝ] ℝ :=
    ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ]
  SobolevMultiplication.multiplicationData (fun _ _ => (P i).prod 0)
    contDiff_const (fun _ _ _ => rfl) 0

private theorem component_operator (m : ℕ) (i : Fin 2) :
    ∃ P : Space m →L[ℝ] Space m, ∀ v, scalar m (P v) = Multiplier.slot i (physical m v) := by
  let P := SobolevPullbackOperator.operator (componentData i) m
  let A := (scalar m).comp P
  let B := (Multiplier.slot i).comp (physical m)
  refine ⟨P, fun v => ?_⟩
  suffices h : ⇑A = ⇑B from congrFun h v
  apply (ofSmooth_dense m).equalizer A.continuous B.continuous
  funext u
  change scalar m (SobolevPullbackOperator.operator (componentData i) m (ofSmooth m u)) =
    Multiplier.slot i (physical m (ofSmooth m u))
  rw [operator_ofSmooth]
  let z := smoothOperator (componentData i) u
  have hs : ∀ᵐ q ∂haar, Multiplier.slot i (physical m (ofSmooth m u)) q =
      (physical m (ofSmooth m u) i q).re :=
    Complex.reCLM.coeFn_compLp (physical m (ofSmooth m u) i)
  apply Lp.ext
  filter_upwards [scalar_ae m (ofSmooth m z), physical_ofSmooth_ae m z 0,
    physical_ofSmooth_ae m u i, hs] with q he hz hu hi
  rw [he, hz, hi, hu]
  fin_cases i <;> rfl

variable {S : ℝ}

theorem reconstruct_vector (w : ℝ → L2)
    (hw : ∀ m, ∃ v : ℝ → Space m, ContDiffOn ℝ ∞ v (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, physical m (v t) = w t) :
    ∃ k : ℝ → C(Torus, Plane), SmoothPath S k ∧
      ∀ t ∈ Icc 0 S, ∀ i, ∀ᵐ q ∂haar, (w t i q).re = component (k t q) i := by
  have hi (i : Fin 2) (m : ℕ) : ∃ v : ℝ → Space m, ContDiffOn ℝ ∞ v (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, scalar m (v t) = Multiplier.slot i (w t) := by
    obtain ⟨v, hv, he⟩ := hw m
    obtain ⟨P, hp⟩ := component_operator m i
    exact ⟨_, P.contDiff.comp_contDiffOn hv, fun t ht => by rw [Function.comp_apply, hp, he t ht]⟩
  choose f he hf using fun i => reconstruct_smooth (fun t => Multiplier.slot i (w t)) (hi i)
  let k := fun t =>
    (⟨fun q => (f 0 t q, f 1 t q),
      (f 0 t).continuous.prodMk (f 1 t).continuous⟩ : C(Torus, Plane))
  refine ⟨k, (hf 0).prodMk (hf 1), fun t ht i => ?_⟩
  have hs : ∀ᵐ q ∂haar, Multiplier.slot i (w t) q = (w t i q).re :=
    Complex.reCLM.coeFn_compLp (w t i)
  filter_upwards [he i t ht, hs] with q hq hiq
  rw [← hiq, ← hq]
  fin_cases i <;> rfl

/-- Physical inverse curl at every time, including the endpoints.
No condition on the scalar mean is imposed. -/
theorem velocity_smooth (hS : 0 ≤ S) (w : ℝ → C(Torus, ℝ))
    (hw : ContDiffOn ℝ ∞ (fun p : ℝ × Plane => scalarLift (w p.1) p.2) (Icc 0 S ×ˢ univ)) :
    ∃ k : ℝ → C(Torus, Plane), SmoothPath S k ∧
      ∀ t ∈ Icc 0 S, ∀ i, ∀ᵐ q ∂haar, (K (encode ((w t).toLp 2 haar ℝ)) i q).re =
        component (k t q) i := by
  apply reconstruct_vector (S := S) (fun t => K (encode ((w t).toLp 2 haar ℝ)))
  intro m
  obtain ⟨v, hv, he⟩ := scalar_lift_smooth hS w hw m
  let L := (RealSobolevScale.lower m (m+1) (Nat.le_succ m)).comp (reconstruct m)
  refine ⟨_, L.contDiff.comp_contDiffOn hv, fun t ht => ?_⟩
  rw [Function.comp_apply, show L (v t) = RealSobolevScale.lower m (m+1) (Nat.le_succ m)
      (reconstruct m (v t)) from rfl, physical_lower, reconstruct_physical, he t ht]

end Planar.Linearised.Periodic
