module

public import Planar.Comparison.Trace
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Pointwise recovery and bounds on individual slices -/

@[expose] public noncomputable section
namespace Planar.Comparison
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {dom : Domain Ω Γ} {A B C L M R S T δ κ ν r q η a b : ℝ}
  {z : Scalar Ω} {e : ℝ → ℝ} {V : ℝ → Plane → Vec} {D : Drift Ω}
  {u : ℝ → Scalar Ω} {W : ℝ → H Ω} {f : ℝ → Plane → ℝ}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) S)
open Metric

/-- The mean oscillation around the chosen representative tends to zero. -/
def LebesguePoint (v : Scalar Ω) (x : Plane) : Prop :=
  Tendsto (fun r : ℝ => ⨍ y in ball x r, |v y - v x| ∂μΩ) (𝓝[>] 0) (𝓝 0)

theorem LebesguePoint.recover (dom : Domain Ω Γ) {x : Plane} (hx : x ∈ Ω)
    (h : LebesguePoint z x) (a b : ℝ) (U : Set Plane) (hu : U ∈ 𝓝 x)
    (hb : ∀ᵐ y ∂μΩ, y ∈ U → |z y - a| ≤ b) : |z x - a| ≤ b := by
  have : IsFiniteMeasure μΩ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  have hi : Integrable (fun y => |z y - z x|) μΩ :=
    (((Lp.memLp z).integrable (by norm_num)).sub (integrable_const (z x))).abs
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp hu
  by_contra! hbad
  obtain ⟨r,hr,hpos,hsmall⟩ := ((h.eventually (gt_mem_nhds (sub_pos.mpr hbad))).and
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < R from
      (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)))).exists
  have hp : 0 < μΩ (ball x r) := by
    rw [Measure.restrict_apply measurableSet_ball]
    exact Measure.measure_pos_of_mem_nhds _
      (inter_mem (ball_mem_nhds x hpos) (dom.isOpen.mem_nhds hx))
  have hm := measure_le_setAverage_pos hp.ne' (measure_ne_top _ _) hi.integrableOn
  obtain ⟨y,⟨hy,hy'⟩,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm.ne'
    (ae_restrict_of_ae hb)
  have h₁ := he (hsub (ball_subset_ball hsmall.le hy))
  have h₂ : |z x - z y| < |z x - a| - b := by rw [abs_sub_comm]; exact hy'.trans_lt hr
  linarith [abs_sub_le (z x) (z y) a]

/-- A uniform a.e. bound survives strong L² limits. -/
theorem bounded_closed (M : ℝ) :
    IsClosed {v : Scalar Ω | ∀ᵐ x ∂μΩ, |v x| ≤ M} := by
  apply IsSeqClosed.isClosed
  intro s t hs ht
  obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  change ∀ᵐ x ∂μΩ, |t x| ≤ M
  filter_upwards [hk,ae_all_iff.mpr (fun n => show ∀ᵐ x ∂μΩ, |s n x| ≤ M from hs n)]
    with x hx h
  exact le_of_tendsto' hx.abs (fun n => h (k n))

/-- The almost everywhere bound in space and time holds on every slice. -/
theorem every_slice (hS : 0 < S) (hc : ContinuousOn u (Icc 0 S))
    (hm : ∀ᵐ t ∂τ, ∀ᵐ x ∂μΩ, |u t x| ≤ M) (t : ℝ) (ht : t ∈ Icc 0 S) :
    ∀ᵐ x ∂μΩ, |u t x| ≤ M := by
  let B := {v : Scalar Ω | ∀ᵐ x ∂μΩ, |v x| ≤ M}
  have h : Ioo 0 S ⊆ Icc 0 S ∩ u ⁻¹' B := by
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    refine ⟨hs',?_⟩
    by_contra hn
    have hn' : ∀ᶠ q in 𝓝 s, u q ∉ B :=
      (hc.continuousAt (Icc_mem_nhds hs.1 hs.2)).eventually
        ((bounded_closed M).isOpen_compl.eventually_mem hn)
    obtain ⟨q,hq,hq',hq''⟩ := frequent ((ae_restrict_iff' measurableSet_Icc).mp hm)
      ((isOpen_Ioo.eventually_mem hs).and hn')
    exact hq'' (hq (Ioo_subset_Icc_self hq'))
  have hu := closure_minimal h (hc.preimage_isClosed_of_isClosed isClosed_Icc (bounded_closed M))
  rw [closure_Ioo hS.ne] at hu
  exact (hu ht).2

end Planar.Comparison
