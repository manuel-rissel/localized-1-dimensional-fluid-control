module
public import SingleControl.AwayGradient
public import Boundary.SmoothBackground
public import Boundary.Contact

/-! # Quadratic gain of the inverse curl away from a prescribed inlet -/
@[expose] public section
namespace SingleControl.Reversal
open LocalizedBoundary LocalizedBoundary.Spatial Set Metric MeasureTheory Filter
open scoped Topology ContDiff

theorem away_velocity {Ω Γ A : Set Plane} (dom : Domain Ω Γ)
    (hA : A ⊆ frontier Ω) (hne : A.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q B ε : ℝ, 0 < q → q < δ/8 → 0 ≤ B → 0 < ε →
      ∀ z : Scalar Ω, (∀ᵐ x ∂volume.restrict Ω, |z x| ≤ B) →
        (∀ᵐ x ∂volume.restrict Ω, q < infDist x A → |z x| ≤ ε) →
        ∀ᵐ x ∂volume.restrict Ω, δ ≤ infDist x A →
          ‖curlVelocity dom z x‖ ≤ C * (B*q^2+ε) := by
  obtain ⟨C,hC,hgrad⟩ := away_gradient dom hA hne hδ
  refine ⟨4*C,by positivity,?_⟩
  intro q B ε hq hq' hB hε z hz hout
  obtain ⟨f,w,hw,hf⟩ := inlet_approx dom hq hB hε.le z hz hout
  have hbound (n : ℕ) : ∀ᵐ x ∂volume.restrict Ω,
      δ ≤ infDist x A → ‖curlVelocity dom (w n) x‖ ≤ 4*C * (B*q^2+ε) := by
    obtain ⟨hs,he,hi,ho⟩ := hf n
    obtain ⟨u,hu,hwall,hl,hv⟩ := dom.smooth_stream hs he
    have H : ∀ x ∈ Ω, planarLap u x = f n x := hl
    have h := hgrad (2*q) B ε (by positivity) (by linarith) hB hε u hu hwall
      (fun x hx => by rw [H x hx]; exact hi x hx)
      (fun x hx => by rw [H x hx]; exact ho x hx)
    filter_upwards [hv,ae_restrict_mem dom.isOpen.measurableSet] with x h₁ hx
    intro hd
    change ‖val Ω (reconstruction dom.curl_bijective (w n)) x‖ ≤ _
    rw [h₁,Function.comp_apply,Arc.turn_norm]
    exact (h x hx hd).trans (by linarith [mul_nonneg hC hε.le])
  have ht := ((curlVelocity dom).continuous.tendsto z).comp hw
  obtain ⟨σ,_,ha⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [ha,ae_all_iff.mpr hbound] with x hx hb
  intro hd
  exact le_of_tendsto hx.norm (Eventually.of_forall fun n => hb (σ n) hd)

end SingleControl.Reversal
