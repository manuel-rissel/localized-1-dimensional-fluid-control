module
public import SingleControl.CalibrationPairing
public import SingleControl.PulseL2Time
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Unmoved and displaced bounds for nonzero-mass preparations -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open SingleControl.Pulse
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000
variable {L δ s d : ℝ} {A E Ω Γ : Set Plane} {f : Frame L}
  {u : Plane → Vec} {ξ : Plane → ℝ} {j : H1 Ω}

variable {b : ℝ → ℝ} {r t z R K M : ℝ}
  {ι : Type} [Fintype ι] {B ρ ℓ e : ℝ}
  {a : ι → ℝ → ℝ} {v : ι → ℝ} {θ : ℝ} {p : Preparation b}
  {Y : Plane → Plane} {W : Flow} {S D : Set Plane} {F : Plane → Plane}

theorem Packet.enveloped (P : Packet f A E δ Y p B K θ ℓ ρ e v a W)
    (ht : t ∈ Icc (e-ρ^2) e) :
    Envelope f A E δ ρ (envelope B) (W t) := by
  have hB := P.windows.nn
  have hρ := P.pos
  have hr := P.small.trans_lt P.fine
  refine ⟨hρ,by unfold envelope; positivity,?_,?_,?_⟩
  · exact P.passive.cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht,hx⟩)
  · intro s d hd
    have hp := (P.slot.packet hρ (hr.le.trans P.tube.small) hB P.windows.wall_bound P.boundary
      ).passive f.length
    have ht' : phase e ρ t ∈ Icc (0:ℝ) 1 := by
      unfold phase
      constructor <;> field_simp <;> linarith [ht.1,ht.2]
    have he := hp.decay ht' s (div_nonneg hd.1 hρ.le)
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd.2 hρ.le) (by norm_num))
    have hc : clock e ρ (phase e ρ t) = t := by unfold clock phase; field_simp; ring
    rw [scaled,hc,mul_div_cancel₀ d hρ.ne',Frame.pull,abs_mul,abs_of_pos hρ,mul_comm ρ] at he
    exact (le_div_iff₀ hρ).mpr he
  · exact fun _ hx => P.tube.core_bound P.passive P.trace ⟨hρ,hr⟩ hB
      P.windows.wall_bound P.boundary P.data P.smooth P.geom ht hx

theorem shifted_envelope {q z : Scalar (interior A)} {ψ : Plane → ℝ}
    (tube : Tube f A E δ) (hp : Envelope f A E δ ρ K ψ)
    (hq : ⇑q =ᵐ[volume.restrict (interior A)] ψ)
    (st : Motion.Step (interior A) S D F (M*ρ)) (m : Motion.Moves S D F q z) :
    ∀ᵐ x ∂volume.restrict (interior A), |z x| ≤ |metricMajorant A δ ρ (K*exp M) x| := by
  let g := metricMajorant A δ ρ (K*exp M)
  have hc : Continuous g :=
    ((continuous_const.mul (Real.continuous_exp.comp
      ((wallDist_continuous A δ).div_const ρ).neg)).div_const _)
  have hh := measurableSet_le (Lp.stronglyMeasurable z).measurable.abs hc.measurable.abs
  have hd : ∀ᵐ x ∂volume.restrict D, |z x| ≤ |g x| := by
    rw [← st.area.map_eq,ae_map_iff st.area.aemeasurable hh]
    filter_upwards [m.transported,hq.filter_mono (ae_mono (Measure.restrict_mono_set _ st.survivors)),
        ae_restrict_mem st.measurable] with x hx he hs
    rw [hx,he]
    refine (hp.wall_bound tube (st.survivors hs)).trans (le_trans ?_ (le_abs_self _))
    have hr := hp.pos
    have h : -(wallDist A δ x / ρ) ≤ M + -(wallDist A δ (F x) / ρ) := by
      have hm := st.small x hs
      rw [dist_comm] at hm
      field_simp
      linarith [wallDist_shift A δ (F x) x]
    unfold g metricMajorant
    rw [mul_assoc,← exp_add]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) hp.nn) hr.le
  filter_upwards [m.discarded,ae_restrict_of_ae ((ae_restrict_iff hh).mp hd)] with x h₁ h₂
  by_cases h : x ∈ D
  · exact h₂ h
  rw [h₁ h,abs_zero]
  exact abs_nonneg _

theorem shifted_physical (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    (K M : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      ∀ {ψ : Plane → ℝ} {q z : Scalar (interior A)} {S D : Set Plane} {F : Plane → Plane},
        Envelope f A E δ ρ K ψ → ⇑q =ᵐ[volume.restrict (interior A)] ψ →
        Motion.Step (interior A) S D F (M*ρ) → Motion.Moves S D F q z →
        PhysicalBounds h ρ C z := by
  obtain ⟨B,hB,he⟩ := tube.metric_majorants
  have hb := zero_lt_one.trans_le hB
  obtain ⟨C,hC,hc⟩ := tube.dominated_bounds h (B*(K*exp M)) (by positivity)
  have ht : Tendsto (fun ρ => B*ρ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).const_mul B).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ using mul_pos hb hρ
  refine ⟨C*B,by positivity,?_⟩
  filter_upwards [ht.eventually hc] with ρ hh
  intro ψ q z S D F hp hq st m
  exact (hh _ (he _ (by positivity) _ hp.pos) z
    (shifted_envelope tube hp hq st m)).rescale hp.pos hB

end SingleControl.Calibration
