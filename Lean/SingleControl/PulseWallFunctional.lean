module

public import SingleControl.PulsePrefixJump
public import PDE.Analysis.WeakCompactness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A bounded trace functional from the packet potentials

The normalized Dirichlet potentials are bounded in L². A weak cluster
point represents all the smooth-test wall moments simultaneously.
Uniqueness follows from the density of smooth test curls.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary LocalizedBoundary.Spatial PDE.Analysis.WeakCompactness
open scoped InnerProductSpace

private theorem functional_of_cluster {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (F : ℝ → H) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖F r‖ ≤ C) :
    ∃ D : H →L[ℝ] ℝ, ∀ (w : H) (a : ℝ),
      Tendsto (fun r => ⟪F r,w⟫_ℝ) (𝓝[>] 0) (𝓝 a) → D w = a := by
  let G (r : ℝ) := if ‖F r‖ ≤ C then F r else 0
  have hg : Bornology.IsBounded (range G) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C,?_⟩
    rintro _ ⟨r,rfl⟩
    unfold G
    split_ifs with h
    · exact h
    · rwa [norm_zero]
  obtain ⟨v,U,hU,hv⟩ := exists_ultrafilter_tendsto_weak_of_isBounded_range_filter
    (𝓝[>] 0) G hg
  refine ⟨innerSL ℝ v,fun w a hw => ?_⟩
  have ht : Tendsto (fun r => ⟪w,G r⟫_ℝ) U (𝓝 ⟪w,v⟫_ℝ) :=
    tendsto_evaluation hv (innerSL ℝ w)
  rw [innerSL_apply_apply,real_inner_comm]
  refine tendsto_nhds_unique ht ((hw.mono_left hU).congr' ?_)
  filter_upwards [hb.filter_mono hU] with r hr
  unfold G
  rw [ite_eq_left hr,real_inner_comm]

variable {L δ : ℝ} {m : ℕ} {A E Γ : Set Plane} {f : Frame L} {Y : Plane → Plane}
  {φ : Fin m → ℝ → ℝ} {d : ListData m}

def WallFunctional (T : Tube f A E δ) (Y : Plane → Plane) (d : ListData m)
    (φ : Fin m → ℝ → ℝ) (j : Fin m) (D : Scalar (interior A) →L[ℝ] ℝ) :=
  ∀ (ξ : Plane → ℝ) (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ), (∀ x ∈ frontier A, ξ x = 0) →
    D (T.laplaceTest (hξ.of_le (by simp))) = response f Y d φ ξ j

theorem Tube.response_functional (T : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) (hper : ∀ j, Function.Periodic (φ j) L)
    (hs : Solvable f A Y d φ δ) (j : Fin m) :
    ∃! D, WallFunctional T Y d φ j D := by
  classical
  obtain ⟨u,hu⟩ := hs.family
  have hv := f.profiles hY (hφ j) (hper j) (d.valid j) (d.A j)
  obtain ⟨C,hC,hc⟩ := T.time_packet dom hv (contDiff_const.smul hY) 0
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ p : Scalar (interior A),
      ⇑p =ᵐ[volume.restrict (interior A)] u j r 0 ∧ PhysicalBounds dom r C p := by
    filter_upwards [hc,Ioo_mem_nhdsGT T.depth] with r hr h
    obtain ⟨P,hP⟩ := (hr 0 (u j r) (hu j r h).1 (hu j r h).2).1
    have ht : (0:ℝ) ∈ Icc (0-r^2) 0 := right_mem_Icc.mpr (sub_le_self _ (sq_nonneg _))
    exact ⟨P 0,hP.represents 0 ht,hP.physical 0 ht⟩
  let p (r : ℝ) := if h : ∃ v : Scalar (interior A),
      ⇑v =ᵐ[volume.restrict (interior A)] u j r 0 ∧ PhysicalBounds dom r C v
    then h.choose else 0
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ⇑(p r) =ᵐ[volume.restrict (interior A)] u j r 0 ∧ PhysicalBounds dom r C (p r) := by
    filter_upwards [he] with r h
    simpa only [p,dite_eq_left h] using h.choose_spec
  let F (r : ℝ) := (-r⁻¹) • potentialMap dom (p r)
  have hb : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖F r‖ ≤ C*√(volume.real (interior A)) := by
    filter_upwards [hp] with r hr
    have hr' := hr.2.pos
    unfold F
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_inv,abs_of_pos hr']
    exact (mul_le_mul_of_nonneg_left hr.2.potential (inv_nonneg.mpr hr'.le)).trans_eq
      (by field_simp)
  obtain ⟨D,hD⟩ := functional_of_cluster F (by positivity) hb
  have hd : WallFunctional T Y d φ j D := by
    intro ξ hξ hwξ
    apply hD
    have ht := T.pairing (u j) (fun _ => 0) hv (contDiff_const.smul hY) hξ hwξ
      (fun r h => (hu j r h).1) (fun r h => (hu j r h).2)
    have ht' : Tendsto (fun r => -((∫ x in interior A, u j r 0 x * ξ x) / r)) (𝓝[>] 0)
        (𝓝 (response f Y d φ ξ j)) := by
      simpa only [response,direction,Frame.scale_flux,Pi.smul_apply,smul_eq_mul,neg_neg] using! ht.neg
    refine ht'.congr' ?_
    filter_upwards [hp] with r hr
    unfold F
    rw [real_inner_smul_left,potential_pairing,T.packet_sign dom _ hwξ hr.1,neg_neg]
    ring
  refine ⟨D,hd,?_⟩
  intro D' hd'
  apply ContinuousLinearMap.ext
  intro w
  refine (testSpace_dense dom.isOpen).induction_on
    (p := fun v => D' v = D v) w (isClosed_eq D'.continuous D.continuous) ?_
  intro a
  obtain ⟨ξ,hξ,hz,h⟩ := T.test_stream dom a
  change D' a.val = D a.val
  rw [← h,hd' ξ hξ hz,hd ξ hξ hz]

end SingleControl.Pulse.Cartesian
