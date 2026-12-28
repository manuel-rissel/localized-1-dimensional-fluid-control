module
public import Boundary.ActiveRecovery
public import Boundary.ControlFeedback
public import Boundary.FeedbackSolve

/-!
# Controlled evolution with prescribed force

The controls and the derivative of the second control are continuous
in a compact parameter. The first control is common to this family.
The velocity at the last time is recovered from the curl remainder
when both controls vanish there.
-/
@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {w : HarmonicLifts c}
  {P : Type*} [TopologicalSpace P] [CompactSpace P]

/-- Retain the full Dirichlet gradient in the solution of the controlled problem. -/
def ScalarSegment.graphBound {l : TraceLifts w} {ν a b : ℝ} {F : ℝ → H Ω} {x : X Ω}
    {α β : ℝ → ℝ} (s : ScalarSegment l ν a b F x α β) : Prop :=
  ∃ G : ℝ → H Ω, MemLp G 2 (volume.restrict (Icc a b)) ∧
    ∀ᵐ t ∂volume.restrict (Icc a b), DirichletGraph (s.z t) (G t)

/-- For a strong initial velocity, solve on a translated interval.
The affine correction contains all terms contributed by the prescribed
background. Its time derivative is included in the correction. -/
theorem TraceLifts.evolution (l : TraceLifts w) {ν b D : ℝ} (hν : 0 < ν) (hD : 0 < D)
    (x : X Ω) (F : ℝ → H Ω)
    (hf : MemLp (fun t => F (b+t)) 2 (volume.restrict (Icc 0 D)))
    (α : ℝ → ℝ) (β : P → ℝ → ℝ)
    (ha : ContDiff ℝ ∞ α) (hb : ∀ p, ContDiff ℝ ∞ (β p))
    (hc : Continuous (fun y : P × ℝ => β y.1 y.2))
    (hd : Continuous (fun y : P × ℝ => deriv (β y.1) y.2)) :
    ∃ u : P → C(Icc (0:ℝ) D,Scalar Ω), Continuous u ∧ ∀ p,
      ∃ s : ScalarSegment l ν b (b+D) F x α (β p),
        s.graphBound ∧ ∀ t : Icc (0:ℝ) D, s.z (b+t) = u p t := by
  obtain ⟨A,B,hA,hB⟩ := l.backgrounds
  obtain ⟨m⟩ := A.action w.mean.dom
  obtain ⟨n⟩ := B.action w.mean.dom
  obtain ⟨d,he⟩ := m.feedback n w.mean.dom ν b ha hc hd
  obtain ⟨u,hcont,hu⟩ := d.solve w.mean.dom hν hD x _ hf
  refine ⟨u,hcont,?_⟩
  intro p
  obtain ⟨a,q,hq⟩ := hu p
  have hload (t : ℝ) (ht : t ∈ Icc 0 D) :
      d.input hD (fun r => F (b+r)) p (u p) t = F (b+t) +
        m.load n ν (α (b+t)) (β p (b+t)) (deriv α (b+t)) (deriv (β p) (b+t))
          (w.mean.dom.tangent (q.z t)) := by
    rw [Feedback.input, Feedback.correction, Set.projIcc_of_mem _ ht,
      ← hq ⟨t,ht⟩, he]
  obtain ⟨s,hs⟩ := l.recover_segment hA hB m n hD ha (hb p)
    (d.input_mem hD _ hf p (u p)) q hload
  refine ⟨s,?_,fun t => ?_⟩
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
  simpa only [add_sub_cancel_left] using hq t

/-- The reconstructed terminal value varies continuously. No estimate
uniform in the duration, viscosity or number of cycles is needed here. -/
theorem TraceLifts.endpoints (l : TraceLifts w) {ν b D : ℝ}
    (hν : 0 < ν) (hD : 0 < D) (hDb : D ≤ b)
    (x : X Ω) (F : ℝ → H Ω) (hf : MemLp F 2 (volume.restrict (Icc 0 b)))
    (α : ℝ → ℝ) (β : P → ℝ → ℝ)
    (ha : ContDiff ℝ ∞ α) (hb : ∀ p, ContDiff ℝ ∞ (β p))
    (hc : Continuous (fun y : P × ℝ => β y.1 y.2))
    (hd : Continuous (fun y : P × ℝ => deriv (β y.1) y.2)) :
    ∃ U : C(P,H Ω), ∀ p, ∃ s : ScalarSegment l ν (b-D) b F x α (β p),
      s.graphBound ∧ val Ω (reconstruction w.mean.dom.curl_bijective (s.z b)) = U p := by
  obtain ⟨u,hu,he⟩ := l.evolution hν hD x F (Free.shift_force hf hD.le hDb) α β ha hb hc hd
  let e : Icc (0:ℝ) D := ⟨D,right_mem_Icc.mpr hD.le⟩
  have hc' : Continuous fun p => val Ω (reconstruction w.mean.dom.curl_bijective (u p e)) :=
    (val Ω).continuous.comp ((reconstruction w.mean.dom.curl_bijective).continuous.comp
      (hu.eval continuous_const))
  refine ⟨⟨_,hc'⟩,?_⟩
  intro p
  specialize he p
  rw [sub_add_cancel] at he
  obtain ⟨s,hg,hs⟩ := he
  have hz := hs e
  change s.z (b-D+D) = _ at hz
  rw [sub_add_cancel] at hz
  exact ⟨s,hg,by rw [hz]; rfl⟩

end LocalizedBoundary
