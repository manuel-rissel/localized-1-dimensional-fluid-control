module
public import SingleControl.InjectDependCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Energy estimate for a difference corrected by its boundary lift -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {dom : Domain Ω Γ} {a b e : ℝ → ℝ}
  {u v : Scalar Ω} {V Dg : H Ω} {L : Lift Ω ψ} {Y : ℝ → H Ω} {δ : ℝ}


theorem corrected_energy (hS : 0 < S) (hz : ContinuousOn z (Icc 0 S))
    (hw : WeakFlux S z J) (hj : MemLp J 2 τ) (hg : MemLp G 2 τ)
    (hd : ∀ᵐ t ∂τ, DirichletGraph (z t) (G t)) (hf : MemLp F 2 τ)
    (hk : IntegrableOn b (Icc 0 S)) (hn : ∀ t, 0 ≤ b t)
    (hp : ∀ᵐ t ∂τ, 2 * ⟪G t,J t⟫_ℝ ≤ b t * (‖z t‖^2 + δ^2) + 2*‖F t‖^2) :
    ‖z S‖^2 ≤ Real.exp (∫ t in (0:ℝ)..S, b t) * (‖z 0‖^2 + δ^2 + 2*work S F) := by
  let f (t : ℝ) := ‖z t‖^2 + δ^2
  have hc : ContinuousOn f (Icc 0 S) := (hz.norm.pow 2).add continuousOn_const
  have hi : IntegrableOn (fun t => ⟪G t,J t⟫_ℝ) (Icc 0 S) :=
    (hg.norm.integrable_mul hj.norm).mono'
      (hg.aestronglyMeasurable.inner hj.aestronglyMeasurable)
      (Eventually.of_forall fun _ => norm_inner_le_norm _ _)
  have hF : IntegrableOn (fun t => ‖F t‖^2) (Icc 0 S) := hf.integrable_norm_pow (by norm_num)
  refine (le_add_of_nonneg_right (sq_nonneg δ)).trans
    (gronwall_majorant hc hk (Eventually.of_forall hn) ?_ S (right_mem_Icc.mpr hS.le))
  intro t ht
  have hs : Ioc 0 t ⊆ Icc 0 S := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have he := hw.chain hz hj hg hd ht
  rw [intervalIntegral.integral_of_le ht.1] at he ⊢
  have h₁ := (hk.mul_continuousOn hc isCompact_Icc).mono_set hs
  have h₂ := (hF.mono_set hs).const_mul 2
  have h := integral_mono_ae ((hi.mono_set hs).const_mul 2) (h₁.add h₂)
    (ae_restrict_of_ae_restrict_of_subset hs hp)
  rw [integral_const_mul,integral_add' h₁ h₂,integral_const_mul] at h
  have hb := integral_mono_measure (Measure.restrict_mono_set _ hs)
    (Eventually.of_forall fun _ => sq_nonneg _) hF
  unfold work
  change ‖z t‖^2 + δ^2 ≤ _ + ∫ s in Ioc (0:ℝ) t, b s * f s
  linarith only [h,he,hb]

end SingleControl.Injection
