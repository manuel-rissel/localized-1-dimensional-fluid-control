module
public import SingleControl.DataFeedback
import Mathlib.Tactic.Linarith

/-! # Strong continuity for controlled scalar segments with all data varying -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology
variable {Ω Γ : Set Plane} {ν K T : ℝ}

variable [pa : GatePair] {d₀ : Chart Ω Γ} {w : HarmonicLifts d₀}
  {P : Type} [TopologicalSpace P] [CompactSpace P] {b D : ℝ}

theorem joint_evolution (l : TraceLifts w) (hν : 0 < ν) (hD : 0 < D)
    (x : P → X Ω) (hx : Continuous (fun p => curl Ω (x p)))
    (F : P → ℝ → H Ω) (f : C(P,Lp (H Ω) 2 (volume.restrict (Icc (0:ℝ) D))))
    (hf : ∀ p, ⇑(f p) =ᵐ[volume.restrict (Icc (0:ℝ) D)] fun t => F p (b+t))
    (α β : P → ℝ → ℝ)
    (ha : ∀ p, ContDiff ℝ ∞ (α p)) (hb : ∀ p, ContDiff ℝ ∞ (β p))
    (ca : Continuous (fun y : P × ℝ => α y.1 y.2))
    (da : Continuous (fun y : P × ℝ => deriv (α y.1) y.2))
    (cb : Continuous (fun y : P × ℝ => β y.1 y.2))
    (db : Continuous (fun y : P × ℝ => deriv (β y.1) y.2)) :
    ∃ z : C(P,Scalar Ω), ∀ p, ∃ s : ScalarSegment l ν b (b+D) (F p) (x p) (α p) (β p),
      s.graphBound ∧ z p = s.z (b+D) := by
  obtain ⟨A,B,hA,hB⟩ := l.backgrounds
  obtain ⟨m⟩ := A.action w.mean.dom
  obtain ⟨n⟩ := B.action w.mean.dom
  obtain ⟨d,he⟩ := joint_feedback m n w.mean.dom ν b ca da cb db
  have hm p := (Lp.memLp (f p)).ae_eq (hf p)
  have hv (p : P) : ∃ u : C(Icc (0:ℝ) D,Scalar Ω),
      ∃ (a : EnergyVelocity Ω ν D (val Ω (x p)) (d.input hD (fun t => F p (b+t)) p u))
        (q : CurlPath a), ∀ t : Icc (0:ℝ) D, q.z t = u t := by
    obtain ⟨u,_,hu⟩ := d.solve w.mean.dom hν hD (x p) _ (hm p)
    exact ⟨u p,hu p⟩
  choose u a r hr using hv
  have hc := continuous_feedback d hD x f (fun p t => F p (b+t)) u a r
    w.mean.dom hν hx f.continuous hf hr
  refine ⟨⟨fun p => (r p).z D,hc⟩,?_⟩
  intro p
  let q := r p
  have hq := hr p
  have hload (t : ℝ) (ht : t ∈ Icc 0 D) :
      d.input hD (fun r => F p (b+r)) p (u p) t = F p (b+t) +
        m.load n ν (α p (b+t)) (β p (b+t)) (deriv (α p) (b+t)) (deriv (β p) (b+t))
          (w.mean.dom.tangent (q.z t)) := by
    rw [Feedback.input, Feedback.correction, Set.projIcc_of_mem _ ht,
      ← hq ⟨t,ht⟩, he]
  obtain ⟨s,hs⟩ := l.recover_segment hA hB m n hD (ha p) (hb p)
    (d.input_mem hD _ (hm p) p (u p)) q hload
  refine ⟨s,?_,?_⟩
  · have hμ : MeasurePreserving (fun t : ℝ => t-b) (volume.restrict (Icc b (b+D)))
        (volume.restrict (Icc 0 D)) := by
      have he' : (fun t : ℝ => t-b) ⁻¹' Icc 0 D = Icc b (b+D) := by
        ext t
        simp only [mem_preimage,mem_Icc]
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
      rw [← he']
      exact (measurePreserving_sub_right volume b).restrict_preimage measurableSet_Icc
    refine ⟨fun t => q.G (t-b), q.dissipation.comp_measurePreserving hμ, ?_⟩
    rw [hs]
    exact hμ.quasiMeasurePreserving.ae q.gradient
  rw [hs]
  change q.z D = q.z (b+D-b)
  rw [add_sub_cancel_left]

end SingleControl.Reversal
