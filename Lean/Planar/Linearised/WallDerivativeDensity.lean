module

public import Planar.Linearised.Torus.TransportDerivative

/-! # Passing a two-time derivative from a dense domain

The integral identity is continuous in the high norm of the input.
Passing it to the closure before differentiation avoids estimates
of time difference quotients near an endpoint.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Kernel

open Set MeasureTheory
variable {S : ℝ} {E X D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "I" => Time S
set_option maxHeartbeats 600000

theorem derivative_of_dense (K : Kernel S E) (J : X →L[ℝ] E) (B : I → X →L[ℝ] E)
    (hb : Continuous (fun p : I × X => B p.1 p.2)) (b : I)
    (e : D → X) (hd : DenseRange e)
    (he : ∀ v, ∃ f : ℝ → E, ∀ a : I,
      f a = K.op b a (J (e v)) ∧ HasDerivAt f (K.op b a (B a (e v))) a)
    (t : I) (v : X) :
    HasDerivWithinAt (fun r => K.op b (K.clip r) (J v))
      (K.op b t (B t v)) (Icc 0 S) t := by
  let d := fun y r => K.op b (K.clip r) (B (K.clip r) y)
  have hc : Continuous (Function.uncurry d) :=
    K.strong.comp ((continuous_const.prodMk (K.clip_continuous.comp continuous_snd)).prodMk
      (hb.comp ((K.clip_continuous.comp continuous_snd).prodMk continuous_fst)))
  have hd' (y : X) : Continuous (d y) := hc.comp (continuous_const.prodMk continuous_id)
  have hu (a : I) : K.op b a (J v) = K.op b (K.clip 0) (J v) +
      ∫ r in (0:ℝ)..(a:ℝ), d v r := by
    refine hd.induction_on v ?_ ?_
    · apply isClosed_eq ((K.op b a).continuous.comp J.continuous)
      apply Continuous.add ((K.op b (K.clip 0)).continuous.comp J.continuous)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc continuous_const
    · intro w
      obtain ⟨f,hf⟩ := he w
      have ht (r : ℝ) (hr : r ∈ uIcc 0 (a:ℝ)) : HasDerivAt f (d (e w) r) r := by
        have hh := uIcc_subset_Icc (left_mem_Icc.mpr K.time) a.property hr
        unfold d
        rw [clip, projIcc_of_mem K.time hh]
        exact (hf ⟨r,hh⟩).2
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt ht ((hd' (e w)).intervalIntegrable 0 a)
      have hz : K.op b (K.clip 0) (J (e w)) = f 0 := by
        rw [clip, projIcc_of_mem K.time (left_mem_Icc.mpr K.time)]
        exact (hf ⟨0,left_mem_Icc.mpr K.time⟩).1.symm
      rw [hi,hz,← (hf a).1]
      abel
  have hp := (intervalIntegral.integral_hasDerivAt_right ((hd' v).intervalIntegrable 0 t)
    ((hd' v).stronglyMeasurableAtFilter _ _) (hd' v).continuousAt).const_add (K.op b (K.clip 0) (J v))
  rw [show d v t = K.op b t (B t v) by simp only [d, clip_eq]] at hp
  refine hp.hasDerivWithinAt.congr ?_ ?_
  · intro r hr
    have h := hu (K.clip r)
    rw [show (K.clip r : ℝ) = r from congrArg Subtype.val (projIcc_of_mem K.time hr)] at h
    exact h
  · rw [clip_eq]
    exact hu t

end Planar.Linearised.Kernel
