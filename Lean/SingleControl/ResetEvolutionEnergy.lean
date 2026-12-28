module
public import SingleControl.ResetEvolutionJoin

/-! # Enstrophy of the exact averaging mesh -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
variable {Ω Γ : Set Plane} {ν a b s t δ M : ℝ} {q e : Scalar Ω} {F : ℝ → H Ω}
  {z : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B : Scalar Ω →L[ℝ] H Ω}

theorem Step.energy (p : Step ν δ F q) (dom : Domain Ω Γ) (hν : 0 < ν)
    (hf : MemLp F 2 (volume.restrict (Icc 0 δ))) (ht : t ∈ Icc 0 δ) :
    ‖p.path.z t‖^2 + ν * cost p.path.G 0 t ≤ ‖q‖^2 + ν⁻¹ * cost F 0 t := by
  have he := p.path.causal_energy dom hν hf t ht
  rwa [p.input,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at he

theorem Step.control (p : Step ν δ F q) (dom : Domain Ω Γ) (hν : 0 < ν)
    (hf : MemLp F 2 (volume.restrict (Icc 0 δ))) (ht : t ∈ Icc 0 δ) :
    ‖p.path.z t‖^2 ≤ ‖q‖^2 + ν⁻¹ * cost F 0 δ := by
  have h := p.energy dom hν hf ht
  exact ((le_add_of_nonneg_right (mul_nonneg hν.le (cost_nonneg _ _ _))).trans h).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (cost_mono (Ioo_subset_Ioo_right ht.2) hf)
      (by positivity)) _)

theorem Mesh.energy (h : Mesh ν δ F q e B b z G V) (dom : Domain Ω Γ)
    (hν : 0 < ν) (hd : 0 < δ) (hB : Poisson B)
    (hf : MemLp F 2 (volume.restrict (Icc 0 b))) :
    ‖z b‖^2 + ν * cost G 0 b ≤ ‖q‖^2 + ν⁻¹ * cost F 0 b := by
  induction h with
  | first p => exact p.energy dom hν hf (right_mem_Icc.mpr hd.le)
  | @next b z G V prior p ih =>
    have hb := hd.le.trans (prior.length hd)
    have h' := hf.mono_measure (Measure.restrict_mono_set _
      (Icc_subset_Icc_right (le_add_of_nonneg_right hd.le)))
    have hm := shift_mem hb hd.le hf
    have hp := p.energy dom hν hm (right_mem_Icc.mpr hd.le)
    rw [cost_shift F b hd.le,add_zero] at hp
    have hi : Integrable (fun t => ‖p.path.G t‖^2) (volume.restrict (Ioo 0 δ)) :=
      (p.path.dissipation.mono_measure (Measure.restrict_mono_set _ Ioo_subset_Icc_self)).integrable_norm_pow
        (by norm_num)
    rw [stitch_right _ _ (lt_add_of_pos_right b hd),add_sub_cancel_left,
      stitch_cost hb hd.le (prior.compare hd hB).energy hi,
      cost_add hb (le_add_of_nonneg_right hd.le) hf]
    linarith only [hp,ih h',pow_le_pow_left₀ (norm_nonneg _) (average_le e (z b)) 2]

theorem Mesh.bound (h : Mesh ν δ F q e B b z G V) (dom : Domain Ω Γ)
    (hν : 0 < ν) (hd : 0 < δ) (hB : Poisson B)
    (hf : MemLp F 2 (volume.restrict (Icc 0 b))) :
    ‖z b‖^2 ≤ ‖q‖^2 + ν⁻¹ * cost F 0 b :=
  (le_add_of_nonneg_right (mul_nonneg hν.le (cost_nonneg _ _ _))).trans (h.energy dom hν hd hB hf)

theorem Mesh.tail (h : Mesh ν δ F q e B b z G V) (dom : Domain Ω Γ)
    (hν : 0 < ν) (hd : 0 < δ)
    (hf : MemLp F 2 (volume.restrict (Icc 0 b))) (ht : t ∈ Ioc 0 b) :
    ‖z b‖^2 ≤ ‖z t‖^2 + ν⁻¹ * cost F t b := by
  induction h with
  | first p =>
    have he := terminal_energy dom hν hf p.path (Ioc_subset_Icc_self ht)
    rwa [integral_Ioc_eq_integral_Ioo] at he
  | @next b z G V prior p ih =>
    have hb := hd.le.trans (prior.length hd)
    have h' := hf.mono_measure (Measure.restrict_mono_set _
      (Icc_subset_Icc_right (le_add_of_nonneg_right hd.le)))
    have hm := shift_mem hb hd.le hf
    rw [stitch_right _ _ (lt_add_of_pos_right b hd),add_sub_cancel_left]
    rcases le_or_gt t b with htb|hbt
    · have hp := p.control dom hν hm (right_mem_Icc.mpr hd.le)
      rw [cost_shift F b hd.le,add_zero] at hp
      have hi : IntegrableOn (fun r => ‖F r‖^2) (Icc 0 (b+δ)) := hf.integrable_norm_pow (by norm_num)
      have hh : cost F t (b+δ) = cost F t b + cost F b (b+δ) := by
        rw [cost_eq ht.2,cost_eq htb,cost_eq (le_add_of_nonneg_right hd.le)]
        exact (intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le htb).mpr
            (hi.mono_set (Icc_subset_Icc ht.1.le (le_add_of_nonneg_right hd.le))))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le (le_add_of_nonneg_right hd.le)).mpr
            (hi.mono_set (Icc_subset_Icc_left hb)))).symm
      rw [stitch_left _ _ htb,hh]
      linarith only [ih h' ⟨ht.1,htb⟩,hp,pow_le_pow_left₀ (norm_nonneg _) (average_le e (z b)) 2]
    · have ht' : t-b ∈ Icc 0 δ := ⟨sub_nonneg.mpr hbt.le,by linarith [ht.2]⟩
      have he := terminal_energy dom hν hm p.path ht'
      rw [stitch_right _ _ hbt]
      change ‖p.path.z δ‖^2 ≤ ‖p.path.z (t-b)‖^2 + ν⁻¹ * cost F t (b+δ)
      have he' : cost (fun u => F (b+u)) (t-b) δ = cost F t (b+δ) := by
        rw [cost_shift F b ht'.2,add_sub_cancel]
      rw [← he',cost,← integral_Ioc_eq_integral_Ioo]
      exact he

end SingleControl.Reset
