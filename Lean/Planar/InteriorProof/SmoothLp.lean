module

public import Planar.InteriorProof.Homogeneous

/-! # From joint continuity on the closure to L² time derivatives -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {E : Type} [NormedAddCommGroup E] {t ε : ℝ}
local notation "μ" => volume.restrict Ω

theorem uniform_near (dom : Domain Ω Γ) {g : ℝ → Plane → E}
    (hg : Continuous (Function.uncurry g)) (t : ℝ) (hε : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝 t, ∀ x ∈ closure Ω, ‖g s x - g t x‖ ≤ ε := by
  apply dom.bounded.isCompact_closure.eventually_forall_of_forall_eventually
  intro x _
  have h : Continuous (fun p : ℝ × Plane => ‖g p.1 p.2 - g t p.2‖) :=
    (hg.sub (hg.comp (continuous_const.prodMk continuous_snd))).norm
  exact (h.continuousAt (x := (t,x))).eventually
    (ge_mem_nhds (by change ‖g t x - g t x‖ < ε; rwa [sub_self,norm_zero]))

/-- Uniform control on the domain suffices for L² convergence. -/
theorem L2_limit {ι : Type} {l : Filter ι} (dom : Domain Ω Γ)
    {W : ι → Lp E 2 μ} {z : Lp E 2 μ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖W i x - z x‖ ≤ ε) :
    Tendsto W l (𝓝 z) := by
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  let B := (measureUnivNNReal μ : ℝ) ^ (ENNReal.toReal 2)⁻¹
  have hp : 0 ≤ B := by unfold B; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(B+1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [h δ hd] with i hi
  rw [dist_eq_norm]
  have he : ∀ᵐ x ∂μ, ‖(W i - z) x‖ ≤ δ := by
    filter_upwards [Lp.coeFn_sub (W i) z,hi] with x hx hq
    exact hx.symm ▸ hq
  exact (Lp.norm_le_of_ae_bound hd.le he).trans_lt (show B*δ < ε from
    (mul_lt_mul_of_pos_right (lt_add_one B) hd).trans_eq (mul_div_cancel₀ _ (by positivity)))

theorem L2_continuous (dom : Domain Ω Γ) {g : ℝ → Plane → E} {W : ℝ → Lp E 2 μ}
    (hg : Continuous (Function.uncurry g)) (hw : ∀ t, ⇑(W t) =ᵐ[μ] g t) :
    Continuous W := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply L2_limit dom
  intro ε hε
  filter_upwards [uniform_near dom hg t hε] with u hu
  filter_upwards [hw t,hw u,ae_restrict_mem dom.isOpen.measurableSet] with x ht he hx
  rw [ht,he]
  exact hu _ (subset_closure hx)

private theorem slope_close {g r : ℝ → ℝ} {s d : ℝ}
    (hd : ∀ u, HasDerivAt g (r u) u) (ht : t ∈ Metric.ball t d)
    (hs : s ∈ Metric.ball t d) (hne : s ≠ t)
    (hr : ∀ u ∈ Metric.ball t d, ‖r u - r t‖ ≤ ε) :
    ‖(s-t)⁻¹ • (g s - g t) - r t‖ ≤ ε := by
  have hc (x : ℝ) (_ : x ∈ Metric.ball t d) :
      HasDerivWithinAt (fun u => g u - u * r t) (r x - r t) (Metric.ball t d) x := by
    have he := (hd x).sub ((hasDerivAt_id' x).mul_const (r t))
    rw [one_mul] at he
    exact he.hasDerivWithinAt
  have h := (convex_ball t d).norm_image_sub_le_of_norm_hasDerivWithin_le hc hr ht hs
  have hn := sub_ne_zero.mpr hne
  rw [smul_eq_mul, ← inv_mul_cancel_left₀ hn (r t),← mul_sub,norm_mul,norm_inv,
    inv_mul_le_iff₀ (norm_pos_iff.mpr hn),mul_comm ‖s-t‖]
  convert h using 2
  ring

theorem L2_deriv (dom : Domain Ω Γ) {g r : ℝ → Plane → ℝ}
    {W : ℝ → Scalar Ω} {z : Scalar Ω}
    (hr : Continuous (Function.uncurry r)) (hd : ∀ t x, HasDerivAt (fun u => g u x) (r t x) t)
    (hw : ∀ u, ⇑(W u) =ᵐ[μ] g u) (hz : ⇑z =ᵐ[μ] r t) :
    HasDerivAt W z t := by
  rw [hasDerivAt_iff_tendsto_slope]
  apply L2_limit dom
  intro ε hε
  obtain ⟨d,hd',hb⟩ := Metric.eventually_nhds_iff.mp (uniform_near dom hr t hε)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hd'),
    eventually_mem_nhdsWithin] with s hs hne
  rw [slope_def_module]
  filter_upwards [hw s,hw t,hz,Lp.coeFn_sub (W s) (W t),
    Lp.coeFn_smul (s-t)⁻¹ (W s-W t),ae_restrict_mem dom.isOpen.measurableSet]
    with x hu ht he hsub hsm hx
  rw [hsm,Pi.smul_apply,hsub,Pi.sub_apply,hu,ht,he]
  exact slope_close (r := fun u => r u x) (g := fun u => g u x) (fun u => hd u x)
    (Metric.mem_ball_self hd') hs hne (fun u h => hb h _ (subset_closure hx))

end Planar.Interior.Passage
