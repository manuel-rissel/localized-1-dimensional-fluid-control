module

public import Planar.InteriorProof.EulerClock

/-! # Uniform small-scale bounds and a scheduled Euler leg -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Seed
variable {K : Type} [MetricSpace K] [CompactSpace K] {ν h a b s t c T : ℝ}
  {F : ℝ → H Ω} {E : Submodule ℝ (X Ω)} {dom : Domain Ω Γ} {D : Data Ω}
  {Y : Motion Ω} {Z : Curve Ω K}

/-- A single multiplier suffices for all correctors, even though the
threshold for h may depend on the corrector. -/
def BoundedBy (Y : Motion Ω) (s t a : ℝ) : Prop :=
  ∀ u ∈ Icc s t, 2 * ‖(Y.q u).2.2.1‖ + 1 < a

theorem exists_bound (Y : Motion Ω) (s t : ℝ) :
    ∃ a : ℝ, 0 < a ∧ BoundedBy Y s t a := by
  let f (u : ℝ) := 2 * ‖(Y.q u).2.2.1‖ + 1
  have hf : Continuous f := ((continuous_const (y := (2:ℝ))).mul
    Y.cont.snd.snd.fst.norm).add (continuous_const (y := (1:ℝ)))
  obtain ⟨b,hb⟩ := (isCompact_Icc (a := s) (b := t)).bddAbove_image hf.continuousOn
  refine ⟨max b 0 + 1,by positivity,fun u hu => ?_⟩
  exact lt_add_of_le_of_pos ((hb (mem_image_of_mem _ hu)).trans (le_max_left b 0)) one_pos

def Ready (ν h a c : ℝ) (Y : Motion Ω) (Z : Curve Ω K) (s t : ℝ) : Prop :=
  ∀ u ∈ Icc s t, ∀ k,
    2 * ‖(Y.q u).2.2.1 + h • (Z.q (u,k)).2.2.1‖ + 1 < a ∧
    ‖defect ν (Y.q u) (Z.q (u,k)) (Z.r (u,k)) + h • drift ν (Z.q (u,k))‖ < c

theorem ready (ha : BoundedBy Y s t a) (hz : Accuracy dom ν Y Z s t c) :
    ∀ᶠ h : ℝ in 𝓝 0, Ready ν h a c Y Z s t := by
  let I := Icc s t ×ˢ (univ : Set K)
  have hi : IsCompact I := isCompact_Icc.prod isCompact_univ
  have hy : Continuous (fun x : ℝ × ℝ × K => Y.q x.2.1) := Y.cont.comp continuous_snd.fst
  have hq : Continuous (fun x : ℝ × ℝ × K => Z.q x.2) := Z.cont.comp continuous_snd
  have h₁ := uniform_lt hi (m := a) (f := fun d x =>
    2 * ‖(Y.q x.1).2.2.1 + d • (Z.q x).2.2.1‖ + 1)
    (((continuous_const (y := (2 : ℝ))).mul
      (hy.snd.snd.fst.add (continuous_fst.smul hq.snd.snd.fst)).norm).add
      (continuous_const (y := (1:ℝ)))) (by
        intro x hx
        rw [zero_smul ℝ (Z.q x).2.2.1, add_zero]
        exact ha _ hx.1)
  have h₂ := uniform_lt hi (m := c) (f := fun d x =>
    ‖defect ν (Y.q x.1) (Z.q x) (Z.r x) + d • drift ν (Z.q x)‖)
    (by
      have hd : Continuous (fun x : ℝ × ℝ × K =>
          defect ν (Y.q x.2.1) (Z.q x.2) (Z.r x.2)) := by
        unfold defect linearized
        exact (((continuous_const (y := ν)).smul hy.snd.snd.snd).sub
          ((hy.snd.snd.fst.clm_apply hq.fst).add
            (hq.snd.snd.fst.clm_apply hy.fst))).sub (Z.slope.comp continuous_snd)
      exact (hd.add (continuous_fst.smul ((drift_continuous ν).comp hq))).norm)
    (by
      intro x hx
      rw [zero_smul,add_zero]
      exact (hz _ hx.1 _).2)
  filter_upwards [h₁,h₂] with d hd he u hu k
  exact ⟨hd (u,k) ⟨hu,mem_univ _⟩,he (u,k) ⟨hu,mem_univ _⟩⟩

def slice (dom : Domain Ω Γ) (Y : Motion Ω) (Z : Curve Ω K) (h u : ℝ) :
    C(K,X Ω) :=
  ⟨fun k => reconstruction dom.curl_bijective (h⁻¹ • (Y.q u).1 + (Z.q (u,k)).1),
    (reconstruction dom.curl_bijective).continuous.comp
      ((continuous_const (y := h⁻¹ • (Y.q u).1)).add
        (Z.cont.comp (continuous_const.prodMk continuous_id)).fst)⟩

omit [CompactSpace K] in
@[simp] theorem curl_slice (dom : Domain Ω Γ) (Y : Motion Ω) (Z : Curve Ω K) (h u : ℝ) (k : K) :
    curl Ω (slice dom Y Z h u k) = h⁻¹ • (Y.q u).1 + (Z.q (u,k)).1 := curl_reconstruction _ _

theorem leg (hD : D ∈ valid dom) (hjump : reconstruction dom.curl_bijective D.1 ∈ E)
    (hν : 0 < ν) (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hst : s ≤ t) (hT : T-b = (t-s)*h)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hy : Euler dom Y D s t) (hz : Accuracy dom ν Y Z s t c)
    (hr : Ready ν h a c Y Z s t) :
    Schedule ν F E b (slice dom Y Z h s) T (slice dom Y Z h t)
      (exponent a h b T) (cost ν h c F b T) := by
  have ht : b ≤ T := sub_nonneg.mp (hT.symm ▸ mul_nonneg (sub_nonneg.mpr hst) hh.le)
  have he (u) (hu : u ∈ Icc b T) : clock h b s u ∈ Icc s t := by
    unfold clock
    exact ⟨le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hu.1) hh.le),
      (le_sub_iff_add_le'.mp ((div_le_iff₀ hh).mpr (by rw [← hT]; linarith [hu.2])))⟩
  have hj : reconstruction dom.curl_bijective ((h⁻¹ * h⁻¹) • D.1) ∈ E := by
    rw [map_smul]
    exact (E).smul_mem _ hjump
  have hi (u v) (hvu : clock h b s u = v) :
      (run Y Z h b s).state dom u = slice dom Y Z h v := by
    subst v
    rfl
  rw [← hi b s (by simp [clock]), ← hi T t (by
    unfold clock; rw [hT,mul_div_cancel_right₀ _ hh.ne',add_sub_cancel])]
  apply Curve.schedule (run Y Z h b s) ((valid dom).smul_mem (h⁻¹ * h⁻¹) hD) hj hν hh ha hb ht hf
  · intro u hu k
    exact (valid dom).add_mem ((valid dom).smul_mem _ (hy _ (he u hu)).1) (hz _ (he u hu) k).1
  · intro u hu k
    change 2 * ‖h • (h⁻¹ • Y.q (clock h b s u) + Z.q (clock h b s u,k)).2.2.1‖ + 1 < a
    rw [run_operator hh]
    exact (hr _ (he u hu) k).1
  · intro u hu k
    change ‖h • (drift ν (h⁻¹ • Y.q (clock h b s u) + Z.q (clock h b s u,k)) -
      (h⁻¹ • (h⁻¹ • Y.r (clock h b s u) + Z.r (clock h b s u,k)) -
        (h⁻¹ * h⁻¹) • D.1))‖ < c
    rw [(hy _ (he u hu)).2, run_residual ν hh]
    exact (hr _ (he u hu) k).2

end Planar.Interior.Passage
