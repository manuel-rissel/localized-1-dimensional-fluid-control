module
public import SingleControl.InjectVolume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Restriction of classical divergence lifts to the fluid region -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 360000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {d g ψ : Plane → ℝ} {r : ℝ} {φ : ℝ → ℝ} {V : Plane → Vec}


theorem classical_lift (Ω : Set Plane) (hV : ContDiff ℝ ∞ V) (hk : HasCompactSupport V)
    (hd : divergence V = g) :
    ∃ L : Lift Ω g, ⇑L.V =ᵐ[volume.restrict Ω] V ∧
      ⇑L.q =ᵐ[volume.restrict Ω] g ∧ ⇑L.D =ᵐ[volume.restrict Ω] gradient g := by
  have hg : ContDiff ℝ ∞ g := by rw [← hd]; exact divergence_smooth hV
  have hc : HasCompactSupport g := by rw [← hd]; exact divergence_compact hk
  let A := ofTest Ω V hV.continuous hk
  let D := gradTest Ω g hg hc
  let hq := hg.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume.restrict Ω) hc
  let q := hq.toLp g
  have ha : ⇑A =ᵐ[volume.restrict Ω] V :=
    (hV.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume.restrict Ω) hk).coeFn_toLp
  have hD : ⇑D =ᵐ[volume.restrict Ω] gradient g := gradTest_ae _ _ _ _
  have he : ⇑q =ᵐ[volume.restrict Ω] g := hq.coeFn_toLp
  have ht : LiftGraph q D g := by
    refine ⟨hg,0,0,⟨fun _ => 0,tendsto_const_nhds,by simp⟩,?_,?_⟩
    · filter_upwards [he,Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx hz
      rw [hx,hz,Pi.zero_apply,zero_add]
    · filter_upwards [hD,Lp.coeFn_zero Vec 2 (volume.restrict Ω)] with x hx hz
      rw [hx,hz,Pi.zero_apply,zero_add]
  have hdiv (p : TestSpace Ω) : ⟪testGrad Ω p,A⟫_ℝ = -⟪p.val,q⟫_ℝ := by
    obtain ⟨hs,hk',hu,he'⟩ := representative_represents p
    have hz : ZeroTraceGradient p.val (testGrad Ω p) :=
      gradient_zeroTrace _ hs hk' hu _ he'
    have hi := hz V hV hk
    rw [hd] at hi
    rw [real_inner_comm,inner_ofTest,hi,L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [Real.inner_apply,hx,mul_comm]
  exact ⟨⟨q,D,A,ht,hdiv⟩,ha,he,hD⟩

theorem layer_norm {Y : Type*} [NormedAddCommGroup Y] {u : Plane → Y}
    (v : Lp Y 2 (volume.restrict Ω)) (he : ⇑v =ᵐ[volume.restrict Ω] u)
    (hd : Depth Ω d) (dom : Domain Ω Γ)
    (hc : ∀ x ∈ Ω, r < |d x| → u x = 0) (hm : ∀ x ∈ strip Ω d r, ‖u x‖ ≤ M) :
    ‖v‖^2 ≤ volume.real (strip Ω d r) * M^2 := by
  have hs := hd.strip_measurable dom r
  have hf : volume (strip Ω d r) < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_left) dom.bounded.measure_lt_top
  have hi : IntegrableOn (fun _ => M^2) (strip Ω d r) := integrableOn_const hf.ne
  have ht : IntegrableOn (fun _ => M^2) (strip Ω d r) (volume.restrict Ω) :=
    hi.mono_measure Measure.restrict_le_self
  have hh := integral_mono_ae ((Lp.memLp v).integrable_norm_pow (p := 2) (by norm_num))
    (ht.integrable_indicator hs) (by
      filter_upwards [he,ae_restrict_mem dom.isOpen.measurableSet] with x hx ho
      by_cases h : |d x| ≤ r
      · rw [hx,indicator_of_mem (show x ∈ strip Ω d r from ⟨ho,h⟩)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hm x ⟨ho,h⟩) 2
      · rw [hx,hc x ho (lt_of_not_ge h),indicator_of_notMem
          (show x ∉ strip Ω d r from fun hv => h hv.2)]
        simp)
  rw [integral_indicator hs,Measure.restrict_restrict_of_subset
    (show strip Ω d r ⊆ Ω from inter_subset_left),
    setIntegral_const,smul_eq_mul] at hh
  rw [Lp.norm_sq_eq_integral_norm_sq]
  exact hh

end SingleControl.Injection
