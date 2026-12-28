module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.StrongLinearEvolution

/-! # Bounded perturbations of an isometric transport group

Conjugate the perturbation by the transport, solve the resulting
strongly continuous linear equation and remove the conjugation.
Only differentiation at zero on the original generator domain is needed.
-/

@[expose] public noncomputable section
namespace Planar.Interior.Transport
open Filter FlowAnalysis.StrongLinearEvolution
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem joint (E : ℝ → V →L[ℝ] V) (he : ∀ x, Continuous (fun t => E t x))
    (b : ℝ → ℝ) (hb : Continuous b) (h : ∀ t, ‖E t‖ ≤ b t) :
    Continuous (fun z : ℝ × V => E z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hsmall : Tendsto (fun p : ℝ × V => E p.1 (p.2 - z.2)) (𝓝 z) (𝓝 0) := by
    refine squeeze_zero_norm
      (fun p : ℝ × V => ((E p.1).le_opNorm (p.2 - z.2)).trans
        (mul_le_mul_of_nonneg_right (h p.1) (norm_nonneg _))) ?_
    have hs := ((hb.comp continuous_fst).mul (continuous_snd.sub
      (continuous_const (y := z.2))).norm).tendsto z
    simpa [Pi.mul_def,Function.comp_def] using hs
  have hs := hsmall.add (((he z.2).comp continuous_fst).tendsto z)
  simpa only [ContinuousAt,map_sub,sub_add_cancel,zero_add,Function.comp_def] using hs

private theorem transported_derivative (P E : ℝ → V →L[ℝ] V)
    (h₀ : ∀ f, P 0 f = f) (he : ∀ f, E 0 f = f)
    (hj : Continuous (fun z : ℝ × V => P z.1 z.2)) (f v w : V)
    (hf : HasDerivAt (fun r => P r f) v 0) (hw : HasDerivAt (fun r => E r f) w 0) :
    HasDerivAt (fun r => P r (E r f)) (v + w) 0 := by
  have h : HasDerivAt (fun r => P r (E r f - f)) w 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at hw ⊢
    have ht : Tendsto (fun r : ℝ => r) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hu := (hj.tendsto (0,w)).comp (ht.prodMk_nhds hw)
    simpa only [Function.comp_def,zero_add,h₀,he,sub_self,map_zero,sub_zero,map_smul] using hu
  simpa only [Pi.add_def,map_sub,add_sub_cancel] using hf.add h

/-- Bounded perturbation on the original differentiability domain.
The parameter ranges over all real times, including backward evolution. -/
theorem perturb {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (P : ℝ → V →L[ℝ] V) (h₀ : ∀ f, P 0 f = f)
    (hadd : ∀ t s f, P (t+s) f = P t (P s f)) (hi : ∀ t f, ‖P t f‖ = ‖f‖)
    (hj : Continuous (fun z : ℝ × V => P z.1 z.2)) (C : V →L[ℝ] V) :
    ∃ U : ℝ → V →L[ℝ] V, (∀ f, U 0 f = f) ∧
      (∀ t s f, U (t+s) f = U t (U s f)) ∧
      Continuous (fun z : ℝ × V => U z.1 z.2) ∧
      (∀ f v, HasDerivAt (fun r => P r f) v 0 →
        HasDerivAt (fun r => U r f) (v + C f) 0) ∧
      ∀ f t, HasDerivAt (fun r => P (-r) (U r f)) (P (-t) (C (U t f))) t := by
  let A (t : ℝ) := (P (-t)).comp (C.comp (P t))
  have hA (f : V) : Continuous (fun t => A t f) := by
    have hf : Continuous (fun t => P t f) := hj.comp (continuous_id.prodMk continuous_const)
    exact hj.comp (continuous_neg.prodMk (C.continuous.comp hf))
  have hB (t : ℝ) : ‖A t‖ ≤ ‖C‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    change ‖P (-t) (C (P t f))‖ ≤ _
    rw [hi]
    exact (C.le_opNorm (P t f)).trans_eq (by rw [hi])
  let E := evolutionFrom A hA ‖C‖ (norm_nonneg _) hB 0
  have he (f : V) : E 0 f = f := solutionFrom_initial A 0 f
  have hd (f : V) (t : ℝ) : HasDerivAt (fun r => E r f) (A t (E t f)) t :=
    evolutionFrom_hasDerivAt _ _ _ _ _ _ _ _
  have hc : Continuous (fun z : ℝ × V => E z.1 z.2) :=
    joint E (fun f => continuous_iff_continuousAt.mpr fun t => (hd f t).continuousAt)
      (fun t => Real.exp (‖C‖ * |t - 0|)) (by fun_prop)
      (evolutionFrom_norm_le A hA ‖C‖ (norm_nonneg _) hB 0)
  let U (t : ℝ) := (P t).comp (E t)
  refine ⟨U,fun f => (h₀ _).trans (he f),?_,hj.comp (continuous_fst.prodMk hc),?_,?_⟩
  · intro t s f
    have hconj (r : ℝ) (x : V) : P s (A (r+s) x) = A r (P s x) := by
      change P s (P (-(r+s)) (C (P (r+s) x))) = P (-r) (C (P r (P s x)))
      rw [← hadd,show s + -(r+s) = -r by abel,hadd r s]
    have hsol (r : ℝ) : HasDerivAt (fun a => P s (E (a+s) f)) (A r (P s (E (r+s) f))) r := by
      rw [← hconj]
      exact (P s).hasFDerivAt.comp_hasDerivAt r ((hd f (r+s)).comp_add_const r s)
    have h := solution_unique_from A ‖C‖ (norm_nonneg _) hB
      (fun r => P s (E (r+s) f)) (fun r => E r (U s f)) hsol (hd _) 0
      (by rw [zero_add,he]; rfl)
    change P (t+s) (E (t+s) f) = P t (E t (U s f))
    rw [hadd]
    exact congrArg (P t) (congrFun h t)
  · intro f v hf
    apply transported_derivative P E h₀ he hj f v _ hf
    simpa only [he,A,ContinuousLinearMap.comp_apply,neg_zero,h₀] using hd f 0
  · intro f t
    have heq (r : ℝ) : P (-r) (U r f) = E r f := by
      change P (-r) (P r (E r f)) = _
      rw [← hadd,neg_add_cancel,h₀]
    simp only [heq]
    exact hd f t

end Planar.Interior.Transport
