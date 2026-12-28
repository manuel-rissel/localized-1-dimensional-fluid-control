module

public import Boundary.CurlFlux

/-!
# A uniform enstrophy bound passes to the velocity limit

Every finite curl projection depends continuously on the L² velocity.
Pass to the limit first in a fixed projection, then use convergence of
the scalar expansion. This argument only uses convergence in time L²
through a single subsequence converging at almost every time.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.Domain
open Set Filter MeasureTheory Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} (h : Domain Ω Γ) (m : DirichletModes Ω)
include h m

/-- Lower semicontinuity of enstrophy along strongly convergent velocities. -/
theorem curl_bound_tendsto {α : Type*} {l : Filter α} [l.NeBot] {u : α → X Ω}
    {v : X Ω} {B : ℝ} (hb : ∀ᶠ n in l, ‖curl Ω (u n)‖^2 ≤ B)
    (hv : Tendsto (fun n => val Ω (u n)) l (𝓝 (val Ω v))) : ‖curl Ω v‖^2 ≤ B := by
  have hs : Tendsto (fun s => m.scalarProjection s (curl Ω v)) atTop (𝓝 (curl Ω v)) := by
    simp only [m.scalarProjection_apply]
    exact m.scalar_expansion _
  apply le_of_tendsto (hs.norm.pow 2)
  filter_upwards with s
  let P (w : H Ω) := ∑ i ∈ s, ((-√(m.l i)) * ⟪(m.velocity i).val,w⟫_ℝ) • m.e i
  have hp : Continuous P := continuous_finsetSum s fun i _ =>
    (continuous_const.mul (continuous_const.inner (𝕜 := ℝ) continuous_id)).smul continuous_const
  have he (w : X Ω) : m.scalarProjection s (curl Ω w) = P (val Ω w) := by
    simp only [P,m.scalarProjection_apply,h.curl_coeff m]
  rw [he]
  apply le_of_tendsto (((hp.tendsto _).comp hv).norm.pow 2)
  filter_upwards [hb] with n hn
  change ‖P (val Ω (u n))‖^2 ≤ B
  rw [← he]
  exact (pow_le_pow_left₀ (norm_nonneg _) (m.scalarProjection_bound _ _) 2).trans hn

theorem curl_bound_limit {μ : Measure ℝ}
    (u : ℕ → Lp (X Ω) 2 μ) (v : Lp (X Ω) 2 μ) {B : ℝ}
    (hb : ∀ n, ∀ᵐ t ∂μ, ‖curl Ω (u n t)‖^2 ≤ B)
    (hv : Tendsto (fun n => (val Ω).compLpL 2 μ (u n)) atTop (𝓝 ((val Ω).compLpL 2 μ v))) :
    ∀ᵐ t ∂μ, ‖curl Ω (v t)‖^2 ≤ B := by
  obtain ⟨σ,_,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  filter_upwards [ha,ae_all_iff.mpr hb,(val Ω).coeFn_compLpL v,
    ae_all_iff.mpr (fun n => (val Ω).coeFn_compLpL (u n))] with t ht ht' hw hu
  apply h.curl_bound_tendsto m (l := atTop) (u := fun n => u (σ n) t)
    (Eventually.of_forall fun n => ht' (σ n))
  rw [hw] at ht
  exact ht.congr (fun n => hu (σ n))

/-- The velocity at a given time is determined by the scalar coefficients
of the vorticity and the homogeneous normal trace. -/
theorem curl_value {z : Scalar Ω} {v : H Ω} (hs : v ∈ Solenoidal Ω)
    (he : ∀ i, ⟪m.e i,z⟫_ℝ = (-Real.sqrt (m.l i)) * ⟪(m.velocity i).val,v⟫_ℝ) :
    val Ω (reconstruction h.curl_bijective z) = v := by
  let u := reconstruction h.curl_bijective z
  have hu : curl Ω u = z := curl_reconstruction _ _
  have hc (i : m.ι) : ⟪(m.velocity i).val,val Ω u⟫_ℝ = ⟪(m.velocity i).val,v⟫_ℝ := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr (Real.sqrt_pos_of_pos (m.pos i)).ne')
    rw [← h.curl_coeff m i,hu,he i]
  have hsum := h.velocity_series m (val_mem Ω u)
  simp_rw [hc] at hsum
  exact hsum.unique (h.velocity_series m hs)

end LocalizedBoundary.Domain
