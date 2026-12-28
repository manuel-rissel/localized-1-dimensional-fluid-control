module
public import SingleControl.Theorems.IntegratedCurlRestart
import Mathlib.Tactic.Positivity

/-! # Comparison of the physical and elapsed time gradients -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.IntegratedCurl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν μ K T s a b t E R C : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
  {u : EnergyVelocity Ω ν T x F} {v : EnergyVelocity Ω μ T y G}

variable {d : ℝ} {J J' : ℝ → H Ω} {w w' : H Ω}
  {r : EnergyVelocity Ω ν d w J} {r' : EnergyVelocity Ω μ d w' J'}

theorem shift_time (s b T : ℝ) :
    MeasurePreserving (fun t => s+t) (volume.restrict (Icc (b-s) (T-s)))
      (volume.restrict (Icc b T)) := by
  have he : (fun t => s+t) ⁻¹' Icc b T = Icc (b-s) (T-s) := by
    ext t
    simp only [mem_preimage,mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [← he]
  exact (measurePreserving_add_left volume s).restrict_preimage measurableSet_Icc

/-- The spatial gradient is independent of both the restart and the
choice of a representative for the positive-time vorticity. -/
theorem gradient_shift (hs : s ≤ b) (hd : d = T-s)
    (hu : ∀ t, r.U t = u.U (s+t)) (p : PositiveCurl u b) (q : CurlPath r) :
    (fun t => p.G (s+t)) =ᵐ[volume.restrict (Icc (b-s) (T-s))] q.G := by
  have hJ : Icc (b-s) (T-s) ⊆ Icc 0 d := Icc_subset_Icc (sub_nonneg.mpr hs) hd.ge
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (shift_time s b T).quasiMeasurePreserving.ae p.gradient,
    ae_restrict_of_ae_restrict_of_subset hJ q.gradient] with t ht hp hq
  have h : s+t ∈ Icc b T := by
    rcases ht with ⟨h₁,h₂⟩
    constructor <;> linarith
  obtain ⟨j,hj⟩ := q.strong t (hJ ht)
  have he : p.z (s+t) = q.z t :=
    (p.value _ h j (hj.trans (hu t))).symm.trans (q.value _ (hJ ht) _ hj)
  have hg := hp.sub hq
  rw [he,sub_self] at hg
  exact sub_eq_zero.mp hg.zero_gradient

theorem gradient_cost_le (hs : s ≤ b) (hb : b ≤ T) (hd : d = T-s)
    (hu : ∀ t, r.U t = u.U (s+t)) (hv : ∀ t, r'.U t = v.U (s+t))
    (p : PositiveCurl u b) (q : PositiveCurl v b) (P : CurlPath r) (Q : CurlPath r') :
    (∫ t in Icc b T, ‖p.G t-q.G t‖^2) ≤ cost (P.G-Q.G) 0 d := by
  have he : cost (fun t => (p.G-q.G) (s+t)) (b-s) (T-s) = cost (p.G-q.G) b T := by
    rw [cost_shift _ s (sub_le_sub_right hb s),add_sub_cancel,add_sub_cancel]
  change (∫ t in Icc b T, ‖(p.G-q.G) t‖^2) ≤ _
  rw [integral_Icc_eq_integral_Ioo]
  change cost (p.G-q.G) b T ≤ _
  rw [← he]
  refine le_trans (b := cost (P.G-Q.G) (b-s) (T-s)) ?_
    (cost_mono (Ioo_subset_Ioo (sub_nonneg.mpr hs) hd.ge) (P.dissipation.sub Q.dissipation))
  apply le_of_eq
  rw [cost,cost,restrict_Ioo_eq_restrict_Icc]
  apply integral_congr_ae
  filter_upwards [gradient_shift hs hd hu p P,gradient_shift hs hd hv q Q] with t ht hq
  simp only [Pi.sub_apply,ht,hq]

theorem reconstruction_sq (dom : Domain Ω Γ) (j k : X Ω) :
    ‖j-k‖^2 ≤ ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖^2 *
      ‖curl Ω j-curl Ω k‖^2 := by
  let H := (reconstruction dom.curl_bijective).toContinuousLinearMap
  have h := H.le_opNorm (curl Ω (j-k))
  rw [show H (curl Ω (j-k)) = j-k from reconstruction_curl dom.curl_bijective _,map_sub] at h
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

end SingleControl.Theorems.IntegratedCurl
