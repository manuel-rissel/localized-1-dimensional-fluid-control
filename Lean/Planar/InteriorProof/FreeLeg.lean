module

public import Planar.InteriorProof.TestData

/-! # Comparison on a single physical interval -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable (dom : Domain Ω Γ)
variable {ν h T a c : ℝ} {F : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- A velocity flux representing a given scalar time derivative. -/
def flux : Scalar Ω →L[ℝ] H Ω :=
  (turnField Ω).comp ((val Ω).comp (reconstruction dom.curl_bijective).toContinuousLinearMap)

theorem weak_flux {z r : ℝ → Scalar Ω}
    (hd : ∀ t, HasDerivAt z (r t) t) (hc : Continuous r) :
    WeakFlux T z (fun t => flux dom (r t)) := by
  intro q t _
  have hi : IntervalIntegrable r volume 0 t := hc.intervalIntegrable _ _
  have h := (flux dom).intervalIntegral_comp_comm hi
  simp only [h]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  exact ((graph_curl (Seed.graph q) (reconstruction dom.curl_bijective (z t-z 0))).trans
    (by rw [curl_reconstruction])).symm

/-- The constant c is the scaled residual bound. The body force is kept
in its original space-time L² norm. -/
theorem free_leg (hν : 0 < ν) (hh : 0 < h) (hT : 0 < T) (hF : MemLp F 2 τ)
    (ha : 0 ≤ a) (hsmall : T * (a/h) ≤ 1/2)
    {Q : ℝ → Data Ω} {r : ℝ → Scalar Ω}
    (hc : Continuous Q) (hr : Continuous r)
    (hd : ∀ t, HasDerivAt (fun s => (Q s).1) (r t) t)
    (hv : ∀ t ∈ Icc 0 T, Q t ∈ valid dom)
    (hA : ∀ t ∈ Icc 0 T, 2 * ‖h • (Q t).2.2.1‖ + 1 ≤ a)
    (hB : ∀ t ∈ Icc 0 T, ‖h • (drift ν (Q t) - r t)‖ ≤ c)
    {u v : X Ω} (sol : EnergyVelocity Ω ν T (val Ω u) F) (hend : val Ω v = sol.U T) :
    dist (curl Ω v) (Q T).1 ^ 2 ≤ Real.exp (2 * (T * (a/h))) *
      (dist (curl Ω u) (Q 0).1 ^ 2 +
        (T * (c^2/h) + (1/ν) * (∫ t in (0:ℝ)..T, ‖F t‖^2))) := by
  let f (t : ℝ) := c^2/h + (1/ν) * ‖F t‖^2
  have hi : IntegrableOn (fun t => ‖F t‖^2) (Icc 0 T) :=
    hF.integrable_norm_pow (by norm_num)
  have hf : IntegrableOn f (Icc 0 T) := (integrable_const _).add (hi.const_mul _)
  have hq : MemLp (fun t => (Q t).2.1) 2 τ :=
    hc.snd.fst.continuousOn.memLp_of_subset_isCompact isCompact_Icc measurableSet_Icc (Subset.refl _)
  have hm : MemLp (fun t => flux dom (r t)) 2 τ :=
    ((flux dom).continuous.comp hr).continuousOn.memLp_of_subset_isCompact
      isCompact_Icc measurableSet_Icc (Subset.refl _)
  have hres := Seed.reference_comparison dom hν hT hF (u := u) (v := v)
    (m := reconstruction dom.curl_bijective (Q 0).1)
    (n := reconstruction dom.curl_bijective (Q T).1)
    (z := fun t => (Q t).1) (by rw [curl_reconstruction]) (by rw [curl_reconstruction])
    (weak_flux dom hd hr) hc.fst.continuousOn hm hq
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using valid_graph dom (hv t ht))
    hf (g := fun _ => a/h) (integrable_const _) (fun t => by unfold f; positivity)
    (fun _ => by positivity)
  have hp : ∀ᵐ t ∂τ, ∀ (y : X Ω) (G : H Ω), DirichletGraph (curl Ω y) G →
      2 * ⟪G-(Q t).2.1,curlFlux ν y G (F t) - flux dom (r t)⟫_ℝ ≤
        (a/h) * ‖curl Ω y - (Q t).1‖^2 + f t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    intro y G hg
    refine (data_power dom hν hh (Q t) (hv t ht) (r t) y G (F t) hg).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hA t ht) hh.le)
      (sq_nonneg _)) (add_le_add (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hB t ht) 2) hh.le) le_rfl)
  have hR : (∫ t in (0:ℝ)..T, f t) =
      T * (c^2/h) + (1/ν) * (∫ t in (0:ℝ)..T, ‖F t‖^2) := by
    have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hi
    unfold f
    rw [intervalIntegral.integral_add intervalIntegrable_const (hI.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,sub_zero,smul_eq_mul]
  simpa only [curl_reconstruction] using
    hres hp (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]) hsmall hR.le sol hend

end Planar.Interior.Passage
