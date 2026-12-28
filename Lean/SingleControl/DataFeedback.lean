module
public import SingleControl.DataContinuous

/-! # Joint dependence of the two affine lift coefficients -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology
variable {Ω Γ : Set Plane} {ν K T : ℝ}

theorem joint_feedback {A B : Background Ω} (m : Action A) (n : Action B)
    (h : Domain Ω Γ) (ν b : ℝ) {P : Type*} [TopologicalSpace P]
    {α β : P → ℝ → ℝ}
    (ha : Continuous (fun y : P × ℝ => α y.1 y.2))
    (ha' : Continuous (fun y : P × ℝ => deriv (α y.1) y.2))
    (hb : Continuous (fun y : P × ℝ => β y.1 y.2))
    (hd : Continuous (fun y : P × ℝ => deriv (β y.1) y.2)) :
    ∃ d : Feedback Ω P, ∀ p t z, d.b p t + d.L p t z =
      m.load n ν (α p (b+t)) (β p (b+t)) (deriv (α p) (b+t)) (deriv (β p) (b+t)) (h.tangent z) := by
  let R := (X Ω).subtypeL.comp (reconstruction h.curl_bijective).toContinuousLinearMap
  have ht : Continuous (fun y : P × ℝ => b + y.2) := continuous_const.add continuous_snd
  have ca := ha.comp (continuous_fst.prodMk ht)
  have cb := hb.comp (continuous_fst.prodMk ht)
  have cda := ha'.comp (continuous_fst.prodMk ht)
  have cdb := hd.comp (continuous_fst.prodMk ht)
  refine ⟨⟨fun p t => m.offset n ν (α p (b+t)) (β p (b+t)) (deriv (α p) (b+t)) (deriv (β p) (b+t)),
    fun p t => (m.mixed n (α p (b+t)) (β p (b+t))).comp R, ?_, ?_⟩, fun _ _ _ => rfl⟩
  · unfold Action.offset
    exact ((((ca.smul continuous_const).add (cb.smul continuous_const)).clm_apply
      ((ca.smul continuous_const).add (cb.smul continuous_const))).sub
      (((ca.smul continuous_const).add (cb.smul continuous_const)).const_smul ν)).sub
      ((cda.smul continuous_const).add (cdb.smul continuous_const))
  · unfold Action.mixed
    exact ((ca.smul continuous_const).add (cb.smul continuous_const)).clm_comp continuous_const

end SingleControl.Reversal
