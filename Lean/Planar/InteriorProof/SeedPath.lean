module

public import Planar.InteriorProof.SeedPulse

/-! # Variational pulse families and continuity at positive times -/
@[expose] public noncomputable section
namespace Planar.Interior.Seed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
set_option maxHeartbeats 1600000

variable {K : Type} [MetricSpace K] {w y : X Ω}
  {α : K → ℝ → ℝ}

/-- Coefficients which vary jointly in the parameter and time. -/
structure Coeff (T : ℝ) (α : K → ℝ → ℝ) : Prop where
  pulses : ∀ k, Pulse T (α k)
  derivatives : ∀ n : ℕ, Continuous (fun p : K × ℝ => iteratedDeriv n (α p.1) p.2)
  common : ∃ J : Set ℝ, IsCompact J ∧ J ⊆ Ioo 0 T ∧ ∀ k, tsupport (α k) ⊆ J

def curve (T : ℝ) (α : K → ℝ → ℝ) (ha : Coeff T α) (k : K) : C(Icc (0:ℝ) T,ℝ) :=
  ⟨fun t => α k t, (ha.pulses k).smooth.continuous.comp continuous_subtype_val⟩

theorem curve_continuous (ha : Coeff T α) : Continuous (curve T α ha) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (ha.derivatives 0).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- The bound uses only the work of the fixed, unperturbed pulse. -/
theorem dependence (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (ha : Coeff T α) (k : K)
    {u : EnergyVelocity Ω ν T (val Ω y) (load F (val Ω w) (α k))}
    (q : CurlPath u) :
    ∃ C : ℝ, ∀ l : K, ∀ {v : EnergyVelocity Ω ν T (val Ω y) (load F (val Ω w) (α l))},
    ∀ p : CurlPath v, ∀ t ∈ Icc 0 T,
      ‖p.z t - q.z t‖^2 ≤ C * (‖curve T α ha l - curve T α ha k‖ * ‖val Ω w‖)^2 := by
  have hg := load_mem (ha.pulses k) hf (val Ω w)
  obtain ⟨C,hC,h⟩ := dom.strong_dependence hν hT y _
    (show 0 ≤ ∫ s in Icc 0 T, ‖load F (val Ω w) (α k) s‖^2 from integral_nonneg fun _ => sq_nonneg _)
  refine ⟨C*T,?_⟩
  intro l v p t ht
  let d := curve T α ha l - curve T α ha k
  let D := (‖d‖ * ‖val Ω w‖)^2
  have hl := load_mem (ha.pulses l) hf (val Ω w)
  have hi := (hl.sub hg).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  refine (h _ _ hl hg le_rfl v u p q t ht).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  have hsub : Ioc 0 t ⊆ Icc (0:ℝ) T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  refine le_trans (b := ∫ _ in Ioc (0:ℝ) t, D) ?_ ?_
  · refine integral_mono_ae (hi.mono_measure (Measure.restrict_mono_set _ hsub))
      (integrable_const D) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    change ‖load F (val Ω w) (α l) r - load F (val Ω w) (α k) r‖ ^ 2 ≤ D
    rw [load,load,add_sub_add_left_eq_sub,← sub_smul,norm_smul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (d.norm_coe_le_norm ⟨r,hsub hr⟩) (norm_nonneg _)) 2
  · rw [←intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _)

theorem continuous_paths (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (ha : Coeff T α)
    {u : ∀ k, EnergyVelocity Ω ν T (val Ω y) (load F (val Ω w) (α k))}
    (q : ∀ k, CurlPath (u k)) :
    Continuous (fun p : Icc (0:ℝ) T × K => (q p.2).z p.1) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,k⟩
  obtain ⟨C,h⟩ := dependence dom hν hT hf ha k (q k)
  have htail : Continuous (fun x : Icc (0:ℝ) T × K => (q k).z x.1) :=
    (continuousOn_iff_continuous_domRestrict.mp (q k).continuous).comp continuous_fst
  have hsmall : Tendsto (fun x : Icc (0:ℝ) T × K =>
      C * (‖curve T α ha x.2 - curve T α ha k‖ * ‖val Ω w‖)^2) (𝓝 (t,k)) (𝓝 0) := by
    have hc := ((curve_continuous ha).comp
      (continuous_snd (X := ↥(Icc (0:ℝ) T)))).continuousAt (x := (t,k))
    simpa using (tendsto_const_nhds (x := C)).mul
      (((hc.tendsto.sub_const (curve T α ha k)).norm.mul_const ‖val Ω w‖).pow 2)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := half_pos hε
  filter_upwards [hsmall.eventually (gt_mem_nhds (sq_pos_of_pos he)),
    Metric.tendsto_nhds.mp (htail.continuousAt (x := (t,k))).tendsto (ε/2) he]
    with x h₁ h₂
  have he' : ‖(q x.2).z x.1 - (q k).z x.1‖ < ε/2 :=
    (sq_lt_sq₀ (norm_nonneg _) he.le).mp ((h x.2 (q x.2) x.1 x.1.property).trans_lt h₁)
  rw [←dist_eq_norm] at he'
  exact lt_of_le_of_lt (dist_triangle _ _ _) (by simpa using add_lt_add he' h₂)

theorem causal (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    {G : ℝ → H Ω} (hf : MemLp F 2 τ) (hg : MemLp G 2 τ)
    {u : EnergyVelocity Ω ν T (val Ω y) F} {v : EnergyVelocity Ω ν T (val Ω y) G}
    (p : CurlPath u) (q : CurlPath v)
    {s : ℝ} (hs : s ∈ Icc 0 T) (he : EqOn F G (Icc 0 s)) : p.z s = q.z s := by
  obtain ⟨C,_,h⟩ := dom.strong_dependence hν hT y _
    (show 0 ≤ ∫ r in Icc 0 T, ‖G r‖^2 from integral_nonneg fun _ => sq_nonneg _)
  have h₀ := h _ _ hf hg le_rfl u v p q s hs
  have hi : (∫ r in Ioc (0:ℝ) s, ‖F r - G r‖^2) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    simp [he (Ioc_subset_Icc_self hr)]
  rw [hi,mul_zero] at h₀
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [h₀]))

end Planar.Interior.Seed
