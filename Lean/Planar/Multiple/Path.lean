module

public import Planar.Multiple.Dependence

/-! # Dependence on a finite vector of controls -/

@[expose] public noncomputable section
namespace Planar.Interior.Multiple
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : C(K,X Ω)} {α : K → ι → ℝ → ℝ}
set_option maxHeartbeats 1500000

def curve (w : ι → X Ω) (ha : Packet T α) (k : K) : C(Icc (0:ℝ) T,H Ω) :=
  ⟨fun t => ∑ i, α k i t • val Ω (w i),by
    exact continuous_finsetSum _ fun i _ =>
      ((ha.pulses k i).smooth.continuous.comp continuous_subtype_val).smul continuous_const⟩

theorem curve_continuous (w : ι → X Ω) (ha : Packet T α) : Continuous (curve w ha) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_finsetSum _ fun i _ =>
    (((ha i).derivatives 0).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).smul continuous_const

theorem dependence (dom : Domain Ω Γ) (hν : 0 < ν)
    (hf : MemLp F 2 τ) (ha : Packet T α) (k : K)
    {u : EnergyVelocity Ω ν T (val Ω (y k)) (drive F w (α k))}
    (q : CurlPath u) :
    ∃ C R : ℝ, ∀ l : K, ∀ {v : EnergyVelocity Ω ν T (val Ω (y l)) (drive F w (α l))},
    ∀ p : CurlPath v, ∀ t ∈ Icc 0 T,
      ‖p.z t - q.z t‖^2 ≤ C * (‖curl Ω (y l) - curl Ω (y k)‖^2 +
        R * (‖curve w ha l - curve w ha k‖)^2) := by
  have hg := drive_mem (ha.pulses k) hf w
  obtain ⟨C,R,hC,hR,h⟩ := compare_paths dom hν hg q
  refine ⟨C,R*T,?_⟩
  intro l v p t ht
  let d := curve w ha l - curve w ha k
  let D := (‖d‖)^2
  have hl := drive_mem (ha.pulses l) hf w
  have hi := (hl.sub hg).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  refine (h _ _ hl p t ht).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC
  apply add_le_add le_rfl
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hR
  have hsub : Ioc 0 t ⊆ Icc (0:ℝ) T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  refine le_trans (b := ∫ _ in Ioc (0:ℝ) t, D) ?_ ?_
  · refine integral_mono_ae (hi.mono_measure (Measure.restrict_mono_set _ hsub))
      (integrable_const D) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    change ‖drive F w (α l) r - drive F w (α k) r‖ ^ 2 ≤ D
    rw [drive,drive,add_sub_add_left_eq_sub]
    exact pow_le_pow_left₀ (by positivity) (d.norm_coe_le_norm ⟨r,hsub hr⟩) 2
  · rw [←intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _)

theorem continuous_paths (dom : Domain Ω Γ) (hν : 0 < ν)
    (hf : MemLp F 2 τ) (ha : Packet T α)
    {u : ∀ k, EnergyVelocity Ω ν T (val Ω (y k)) (drive F w (α k))}
    (q : ∀ k, CurlPath (u k)) :
    Continuous (fun p : Icc (0:ℝ) T × K => (q p.2).z p.1) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,k⟩
  obtain ⟨C,R,h⟩ := dependence dom hν hf ha k (q k)
  have htail : Continuous (fun x : Icc (0:ℝ) T × K => (q k).z x.1) :=
    (continuousOn_iff_continuous_domRestrict.mp (q k).continuous).comp continuous_fst
  have hsmall : Tendsto (fun x : Icc (0:ℝ) T × K =>
      C * (‖curl Ω (y x.2) - curl Ω (y k)‖^2 + R * (‖curve w ha x.2 - curve w ha k‖)^2)) (𝓝 (t,k)) (𝓝 0) := by
    have hc := ((curve_continuous w ha).comp
      (continuous_snd (X := ↥(Icc (0:ℝ) T)))).continuousAt (x := (t,k))
    have hd := (((curl Ω).continuous.comp y.continuous).comp
      (continuous_snd (X := ↥(Icc (0:ℝ) T)))).continuousAt (x := (t,k))
    simpa using ((((hd.tendsto.sub_const (curl Ω (y k))).norm).pow 2).add
      (((hc.tendsto.sub_const (curve w ha k)).norm.pow 2).const_mul R)).const_mul C
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := half_pos hε
  filter_upwards [hsmall.eventually (gt_mem_nhds (sq_pos_of_pos he)),
    Metric.tendsto_nhds.mp (htail.continuousAt (x := (t,k))).tendsto (ε/2) he]
    with x h₁ h₂
  have he' : ‖(q x.2).z x.1 - (q k).z x.1‖ < ε/2 :=
    (sq_lt_sq₀ (norm_nonneg _) he.le).mp ((h x.2 (q x.2) x.1 x.1.property).trans_lt h₁)
  rw [←dist_eq_norm] at he'
  exact lt_of_le_of_lt (dist_triangle _ _ _) (by simpa using add_lt_add he' h₂)

end Planar.Interior.Multiple
