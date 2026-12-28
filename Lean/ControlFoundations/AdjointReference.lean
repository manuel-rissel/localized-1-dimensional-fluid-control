module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.AutonomousLinearizedEuler
public import FlowAnalysis.SmoothSobolevLimit
public import FlowAnalysis.PhysicalPhaseSpace
public import FlowAnalysis.SobolevProductEstimates

/-!
# Affine linearized Euler evolution with a fixed source

Evolve the initial time derivative by the homogeneous equation, and take a
primitive in each completed real Sobolev space. Coherence of these primitives
produces a single smooth physical trajectory. The mixed convection loses two
orders in the estimate used here, so differentiating it uses the primitive
at the higher order. The resulting equation allows every smooth solenoidal
source, including the viscous correction to a nonstationary background.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.AdjointReference

open Set FlowAnalysis TorusSobolev RealSmoothSobolev PhysicalPhaseSpace
open CoreTransportSobolev MixedLinearity AutonomousLinearizedEuler
open LinearizedVorticityOperator SobolevProductEstimates

attribute [local irreducible] TorusSobolev.HasOrder

/-- The full mixed convection acting on a smooth perturbation. -/
def linearized (Y : SmoothField) : SmoothField →ₗ[ℝ] SmoothField where
  toFun := mixed Y
  map_add' u v := by
    apply realize_injective 0
    rw [map_add, realize_mixed, realize_mixed, realize_mixed]
    exact projectedMixed_add_right 0 Y u v (smooth _) (smooth _) (smooth _)
      (periodic _) (periodic _) (periodic _)
  map_smul' a v := by
    apply realize_injective 0
    rw [RingHom.id_apply, map_smul, realize_mixed, realize_mixed]
    exact projectedMixed_smul_right 0 Y v (smooth _) (smooth _) (periodic _) (periodic _) a

theorem linearized_bound (Y : SmoothField) (n : ℕ) :
    boundedOnSmooth (n + 2) n (linearized Y) := by
  refine ⟨2 * transportConstant n * ‖realize (n + 2) Y‖,
    mul_nonneg (mul_nonneg (by norm_num) (transportConstant_nonneg n)) (norm_nonneg _), ?_⟩
  intro v
  change ‖realize n (mixed Y v)‖ ≤ _
  rw [realize_mixed]
  exact norm_projectedMixed_le n Y v (smooth _) (smooth _) (periodic _) (periodic _)

private theorem hasDerivAt_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hc : Continuous f) (s : ℝ) :
    HasDerivAt (fun t => ∫ r in (0:ℝ)..t, f r) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- A compatible primitive, constructed simultaneously at every Sobolev order. -/
theorem exists_primitive (W : ℝ → SmoothField)
    (hc : ∀ n, Continuous (fun t => ofSmooth n (W t)))
    (hw : ∀ t, W t ∈ solenoidalFields) :
    ∃ B : ℝ → SmoothField, B 0 = 0 ∧ (∀ t, B t ∈ solenoidalFields) ∧
      ∀ (n : ℕ) (s : ℝ), HasDerivAt (fun t => ofSmooth n (B t)) (ofSmooth n (W s)) s := by
  let I (s : ℝ) (n : ℕ) := ∫ t in (0:ℝ)..s, ofSmooth n (W t)
  have hI (s : ℝ) (n : ℕ) : (I s n).val.val = (I s 0).val.val := by
    change RealSobolevScale.toL2 n (I s n) = RealSobolevScale.toL2 0 (I s 0)
    unfold I
    rw [← (RealSobolevScale.toL2 n).intervalIntegral_comp_comm ((hc n).intervalIntegrable 0 s),
      ← (RealSobolevScale.toL2 0).intervalIntegral_comp_comm ((hc 0).intervalIntegrable 0 s)]
    exact intervalIntegral.integral_congr (fun t _ =>
      (RealSobolevScale.toL2_ofSmooth n (W t)).trans
        (RealSobolevScale.toL2_ofSmooth 0 (W t)).symm)
  let B (s : ℝ) := SmoothSobolevLimit.coherentField (I s) (hI s)
  have he (s : ℝ) (n : ℕ) : ofSmooth n (B s) = I s n :=
    Subtype.ext (SmoothSobolevLimit.realize_coherentField (I s) (hI s) n)
  refine ⟨B, ?_, ?_, ?_⟩
  · apply ofSmooth_injective 0
    rw [he, map_zero]
    exact intervalIntegral.integral_same
  · intro s
    let : CompleteSpace (Sobolev ((0 : ℕ) : ℝ)) :=
      completeSpace_of_nonneg (Nat.cast_nonneg (0 : ℕ))
    apply divergence_zero_of_projection_realize 0
    let P := ((projection ((0 : ℕ) : ℝ)).restrictScalars ℝ).comp (ambient 0)
    change P (ofSmooth 0 (B s)) = ambient 0 (ofSmooth 0 (B s))
    rw [he]
    unfold I
    rw [← P.intervalIntegral_comp_comm ((hc 0).intervalIntegrable 0 s),
      ← (ambient 0).intervalIntegral_comp_comm ((hc 0).intervalIntegrable 0 s)]
    exact intervalIntegral.integral_congr (fun t _ => projection_realize 0 (W t) (hw t))
  · intro n s
    rw [funext (fun t => he t n)]
    exact hasDerivAt_integral (hc n) s

theorem exists_affine (Y v K : SmoothField) (hY : Y ∈ solenoidalFields)
    (hv : v ∈ solenoidalFields) (hK : K ∈ solenoidalFields) :
    ∃ V : ℝ → SmoothField, V 0 = v ∧ (∀ s ∈ Icc (-1 : ℝ) 0, V s ∈ solenoidalFields) ∧
      ∀ n : ℕ, ∀ s ∈ Icc (-1 : ℝ) 0, HasDerivAt (fun t => realize n (V t))
        (realize n K - projectedMixed n Y (V s) (smooth _) (smooth _) (periodic _) (periodic _)) s := by
  let z := K - linearized Y v
  have hz : z ∈ solenoidalFields := solenoidalFields.sub_mem hK (mixed_divergence Y v)
  let W := fromVelocity Y z hY
  have hc (n : ℕ) : Continuous (fun t => ofSmooth n (W t)) :=
    AutonomousVelocity.velocityField_sobolev_continuous Y (RealCurl.smoothOperator z)
      hY (PhysicalMean.physicalMean z) n
  obtain ⟨B, h0, hb, hd⟩ := exists_primitive W hc (fromVelocity_divergence Y z hY)
  refine ⟨fun s => v + B s, by simp only [h0, add_zero],
    fun s _ => solenoidalFields.add_mem hv (hb s), ?_⟩
  intro n s hs
  let : CompleteSpace (Sobolev (n : ℝ)) := completeSpace_of_nonneg (Nat.cast_nonneg n)
  let L := (ambient n).comp (extendOperator (n+2) n (linearized Y) (linearized_bound Y n))
  have hL (u : SmoothField) : L (ofSmooth (n+2) u) = realize n (linearized Y u) := by
    simp only [L, ContinuousLinearMap.comp_apply, extendOperator_ofSmooth, ambient_ofSmooth]
  have hzero (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 0) :
      HasDerivAt (fun r => realize n (W r) + realize n (linearized Y (B r))) 0 t := by
    have hW : HasDerivAt (fun r => realize n (W r)) (-realize n (linearized Y (W t))) t := by
      change HasDerivAt _ (-realize n (mixed Y (W t))) t
      rw [realize_mixed]
      exact fromVelocity_hasDerivAt Y z hY hz n t ht
    have hm := L.hasFDerivAt.comp_hasDerivAt t (hd (n+2) t)
    simp only [Function.comp_def, hL] at hm
    have h := hW.add hm
    rw [neg_add_cancel] at h
    exact h
  have hconst : realize n (W s) + realize n (linearized Y (B s)) = realize n z := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := s) (f' := fun _ => (0 : Sobolev (n:ℝ)))
      (fun t ht => hzero t (by
        rw [uIcc_of_ge hs.2] at ht
        exact ⟨hs.1.trans ht.1, ht.2⟩)) intervalIntegrable_const
    have hw0 : W 0 = z := fromVelocity_initial Y z hY hz
    simp only [intervalIntegral.integral_zero, hw0, h0, map_zero, add_zero] at h
    exact sub_eq_zero.mp h.symm
  have hD := (ambient n).hasFDerivAt.comp_hasDerivAt s (hd n s)
  simp only [Function.comp_def, ambient_ofSmooth] at hD
  have he : realize n K - projectedMixed n Y (v + B s : SmoothField)
      (smooth _) (smooth _) (periodic _) (periodic _) = realize n (W s) := by
    rw [← realize_mixed]
    change realize n K - realize n (linearized Y (v + B s)) = _
    rw [map_add, map_add, ← sub_sub, ← map_sub, ← show z = K - linearized Y v from rfl, ← hconst,
      add_sub_cancel_right]
  simp only [map_add, he]
  exact hD.const_add _
end ControlFoundations.AdjointReference
