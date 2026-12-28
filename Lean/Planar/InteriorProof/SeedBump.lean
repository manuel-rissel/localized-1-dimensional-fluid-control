module

public import Planar.InteriorProof.SeedPath

/-! # Smooth ramps with prescribed amplitude and a common compact support -/
@[expose] public noncomputable section
namespace Planar.Interior.Seed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
set_option maxHeartbeats 1600000

variable {K : Type} [MetricSpace K] {α : K → ℝ → ℝ}

theorem step {s : ℝ} (hs : 0 < s) (hst : s < T) :
    ∃ g β : ℝ → ℝ, (∀ t, HasDerivAt g (β t) t) ∧ Pulse T β ∧
      (∀ t ≤ s, β t = 0) ∧ g s = 0 ∧ g T = 1 ∧ ∀ t, |g t| ≤ 1 := by
  obtain ⟨a,ha,haT⟩ := exists_between hst
  obtain ⟨b,hb,hbT⟩ := exists_between haT
  let g (t : ℝ) := Real.smoothTransition ((t-a)/(b-a))
  have hba := sub_pos.mpr hb
  have hz (t : ℝ) (ht : t < a) : g t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ht.le) hba.le)
  have ho (t : ℝ) (ht : b < t) : g t = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hba).mpr (by linarith))
  have hg : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have hz' (t : ℝ) (ht : t < a) : deriv g t = 0 := by
    have he : g =ᶠ[𝓝 t] (fun _ => 0) := (gt_mem_nhds ht).mono hz
    rw [he.deriv_eq]
    simp
  have hsub : tsupport (deriv g) ⊆ Icc a b := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    refine ⟨le_of_not_gt (fun he => ht (hz' _ he)),le_of_not_gt fun he => ?_⟩
    have hp : g =ᶠ[𝓝 t] (fun _ => 1) := (lt_mem_nhds he).mono ho
    apply ht
    rw [hp.deriv_eq]
    simp
  refine ⟨g,deriv g,fun t => (hg.differentiable (by simp) t).hasDerivAt,
    ⟨ContDiff.deriv' (by simpa using hg),isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsub,
      hsub.trans (Icc_subset_Ioo (hs.trans ha) hbT)⟩,fun t ht => hz' t (ht.trans_lt ha),
      hz s ha,ho T hbT,?_⟩
  intro t
  exact (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le (Real.smoothTransition.le_one _)

theorem Coeff.add (ha : Coeff T α) {β : ℝ → ℝ} (hb : Pulse T β)
    (A : C(K,ℝ)) : Coeff T (fun k => α k + A k • β) := by
  obtain ⟨J,hJ,hsub,hj⟩ := ha.common
  let S := J ∪ tsupport β
  have hc : IsCompact S := hJ.union hb.compact
  have hs : S ⊆ Ioo 0 T := union_subset hsub hb.support
  have hu (k : K) : tsupport (α k + A k • β) ⊆ S :=
    (tsupport_add _ _).trans (union_subset_union (hj k)
      (tsupport_smul_subset_right (fun _ => A k) β))
  refine ⟨fun k => ⟨(ha.pulses k).smooth.add (contDiff_const.smul hb.smooth),
    hc.of_isClosed_subset (isClosed_tsupport _) (hu k), (hu k).trans hs⟩,
    ?_,⟨S,hc,hs,hu⟩⟩
  intro n
  refine ((ha.derivatives n).add ((A.continuous.comp continuous_fst).smul
    ((hb.smooth.continuous_iteratedDeriv n (by simp)).comp continuous_snd))).congr ?_
  intro p
  have h₁ : ContDiff ℝ n (α p.1) := (ha.pulses p.1).smooth.of_le (by simp)
  have h₂ : ContDiff ℝ n (A p.1 • β) := contDiff_const.smul (hb.smooth.of_le (by simp))
  rw [iteratedDeriv_add (h₁.contDiffAt) (h₂.contDiffAt),iteratedDeriv_const_smul_field]
  rfl

theorem Coeff.shift (ha : Coeff T α) {d : ℝ} (hd : 0 ≤ d) :
    Coeff (d+T) (fun k t => α k (t-d)) := by
  obtain ⟨J,hJ,hsub,hj⟩ := ha.common
  let S := (fun r => d+r) '' J
  have hc : IsCompact S := hJ.image (continuous_const.add continuous_id)
  have hs : S ⊆ Ioo 0 (d+T) := by
    rintro _ ⟨r,hr,rfl⟩
    exact ⟨add_pos_of_nonneg_of_pos hd (hsub hr).1, add_lt_add_right (hsub hr).2 _⟩
  have hu (k : K) : tsupport (fun t => α k (t-d)) ⊆ S := by
    intro t ht
    have ht' : t-d ∈ tsupport (α k) :=
      tsupport_comp_subset_preimage (α k) (continuous_id.sub continuous_const) ht
    exact ⟨t-d,hj k ht',by simp⟩
  refine ⟨fun k => ⟨(ha.pulses k).smooth.comp (contDiff_id.sub contDiff_const),
      hc.of_isClosed_subset (isClosed_tsupport _) (hu k),(hu k).trans hs⟩,
    ?_,⟨S,hc,hs,hu⟩⟩
  intro n
  simp only [iteratedDeriv_comp_sub_const]
  exact (ha.derivatives n).comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))

theorem coeff_zero (T : ℝ) : Coeff T (fun (_ : K) (_ : ℝ) => 0) := by
  refine ⟨fun _ => ⟨contDiff_const, HasCompactSupport.zero,by simp⟩,?_,
    ⟨∅,isCompact_empty,empty_subset _,fun _ => by simp⟩⟩
  intro n
  exact ((contDiff_const (c := (0:ℝ)) (𝕜 := ℝ) (E := ℝ) (n := ∞)).continuous_iteratedDeriv
    n (by simp)).comp continuous_snd

end Planar.Interior.Seed
