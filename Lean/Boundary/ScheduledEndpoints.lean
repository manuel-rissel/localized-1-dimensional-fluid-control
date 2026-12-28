module
public import Boundary.Program
public import Boundary.ControlTime
public import Boundary.ControlledEvolution

/-!
# Endpoints of the scheduled evolution

For every sufficiently short control interval, joint smoothness of the
second signal gives continuity of its time derivative in the target
parameter. On a closed parameter ball the controlled evolution therefore
has a continuous endpoint map. The initial velocity may depend on the
length of the interval.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial MeasureTheory Metric Filter
open scoped Topology

theorem TraceLifts.scheduled_endpoints {Ω Γ : Set Plane} {c : Chart Ω Γ}
    {lifts : HarmonicLifts c} (l : TraceLifts lifts) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ν b S : ℝ} {F : ℝ → H Ω} {a : E →ᵃ[ℝ] (Plane → ℝ)} {n : ℕ}
    {α : ℝ → ℝ → ℝ} {β : ℝ → E → ℝ → ℝ}
    (hν : 0 < ν) (hb : 0 < b) (hS : 0 < S) (hF : MemLp F 2 (volume.restrict (Icc 0 b)))
    (hs : Scheduled a S b n α β) (w : ℝ → X Ω) (r : ℝ) :
    ∃ U : ℝ → C(closedBall (0 : E) r, H Ω),
      ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ p : closedBall (0 : E) r,
        ∃ s : ScalarSegment l ν (b-δ*S) b F (w (b-δ*S)) (α δ) (β δ p),
          s.graphBound ∧ val Ω (reconstruction lifts.mean.dom.curl_bijective (s.z b)) = U δ p := by
  let B := closedBall (0 : E) r
  have hc : Continuous (fun y : B × ℝ => (y.1.val,y.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have solve (δ : ℝ) (hδ : 0 < δ) (hle : δ*S ≤ b) :=
    l.endpoints hν (mul_pos hδ hS) hle (w (b-δ*S)) F hF (α δ)
      (fun p : B => β δ p) ((hs δ hδ).1 0).smooth_left
      (fun p => ((hs δ hδ).1 p).smooth_right)
      ((hs δ hδ).2.continuous.comp hc) ((time_derivative (hs δ hδ).2).comp hc)
  choose! U hU using solve
  refine ⟨U,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (div_pos hb hS)).filter_mono nhdsWithin_le_nhds] with δ hδ hd
  exact hU δ hδ ((lt_div_iff₀ hS).mp hd).le

end LocalizedBoundary
