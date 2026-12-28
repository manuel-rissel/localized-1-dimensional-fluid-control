module
public import SingleControl.DataSplit
import Mathlib.Tactic.Positivity

/-! # Joint strong endpoint continuity for controlled nonlinear curl paths -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology
variable {Ω Γ : Set Plane} {ν K T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

variable {P : Type} [TopologicalSpace P] [CompactSpace P]
    (d : Feedback Ω P) (hT : 0 < T)

variable (x : P → X Ω) (f : P → Lp (H Ω) 2 (volume.restrict (Icc (0:ℝ) T)))
    (F : P → ℝ → H Ω)
    (u : P → C(Icc (0:ℝ) T,Scalar Ω))
    (a : ∀ p, EnergyVelocity Ω ν T (val Ω (x p)) (d.input hT (F p) p (u p)))
    (r : ∀ p, CurlPath (a p))

theorem continuous_feedback (dom : Domain Ω Γ) (hν : 0 < ν)
    (hx : Continuous (fun p => curl Ω (x p))) (hf : Continuous f)
    (he : ∀ p, ⇑(f p) =ᵐ[τ] F p)
    (hr : ∀ p, ∀ t : Icc (0:ℝ) T, (r p).z t = u p t) :
    Continuous fun p => (r p).z T := by
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨D,hd,h⟩ := feedback_split d hT
  have hm p := d.input_mem hT _ ((Lp.memLp (f p)).ae_eq (he p)) p (u p)
  refine continuous_iff_continuousAt.mpr fun q => tendsto_iff_dist_tendsto_zero.mpr ?_
  obtain ⟨B,hb,hB⟩ := curl_majorant dom hν hT l (r q) (hm q) hd
  let M (p : P) := B * (‖curl Ω (x p) - curl Ω (x q)‖^2 +
    curlConstant Ω K ν * offsetCost d hT p q (u q) (f p) (f q))
  have h1 : Continuous M := by
    unfold M offsetCost
    have hc := corr_continuous d hT (u q)
    exact continuous_const.mul (((hx.sub continuous_const).norm.pow 2).add
      (continuous_const.mul (continuous_const.mul
        ((continuous_const.mul ((hf.sub continuous_const).norm.pow 2)).add
          (continuous_const.mul ((hc.dist continuous_const).pow 2))))))
  have h2 (p : P) : dist ((r p).z T) ((r q).z T) ≤ Real.sqrt (M p) := by
    rw [dist_eq_norm]
    refine Real.le_sqrt_of_sq_le (hB (r p) _ (hm p) ?_)
    intro t ht
    have hs₀ : Ioc (0:ℝ) t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    refine le_trans ?_ (le_trans (h p q (u p) (u q) (f p) (f q) t ht) (le_of_eq ?_))
    · refine le_of_eq (integral_congr_ae ?_)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hs₀ (he p),
        ae_restrict_of_ae_restrict_of_subset hs₀ (he q)] with s hp hq
      simp only [Feedback.input,hp,hq]
    congr 2
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.trans ht.2⟩
    dsimp only
    rw [← hr p,← hr q,projIcc_of_mem _ hs']
  have hq : Real.sqrt (M q) = 0 := by simp [M,offsetCost]
  exact squeeze_zero (fun _ => dist_nonneg) h2 (hq ▸ (h1.sqrt.tendsto q))

end SingleControl.Reversal
