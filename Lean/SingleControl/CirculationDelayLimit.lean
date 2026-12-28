module
public import SingleControl.CirculationDelayDisk

/-! # Circulation fails to be continuous for the energy norm -/

@[expose] public noncomputable section
namespace SingleControl.CirculationDelay
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open LocalizedBoundary.HalfPlane (plane)
open Planar Planar.Interior Planar.Interior.AngularExample
open SingleControl.Chart (disk disk_domain)
open scoped Topology InnerProductSpace ContDiff

variable {n : ℕ}

theorem annulus_point (hn : 3 ≤ n) {c : ℝ → ℝ} (hc : IsCutoff n c) {x : Plane} (hx : x ∈ disk) :
    ‖c ‖plane.symm x‖ • axisField 0 x - axisField 0 x‖^2 ≤
      (disk \ Shifts.disk 0 (core n)).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hi : x ∈ Shifts.disk 0 (core n)
  · have hv := (Shifts.mem_disk (radii hn).1).mp hi
    rw [map_zero,dist_zero_right] at hv
    rw [hc.2.2.1 _ hv.le,one_smul,sub_self,norm_zero,
      indicator_of_notMem (fun h => h.2 hi)]
    norm_num
  have hs (a : ℝ) (y : Vec) : (a-1) • y = a • y - y := by rw [sub_smul,one_smul]
  rw [indicator_of_mem (show x ∈ disk \ Shifts.disk 0 (core n) from ⟨hx,hi⟩),
    ← hs, norm_smul,solid_norm]
  have h := hc.2.1 ‖plane.symm x‖
  have hh : ‖c ‖plane.symm x‖ - 1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h.2)]
    linarith [h.1]
  have hx' : ‖plane.symm x‖ < 1 := mem_ball_zero_iff.mp hx
  exact pow_le_one₀ (by positivity) ((mul_le_of_le_one_left (norm_nonneg _) hh).trans hx'.le)

theorem radial_bound (hn : 3 ≤ n) {c : ℝ → ℝ} (hχ : IsCutoff n c) {w : X disk}
    (hv : ⇑(val disk w) =ᵐ[volume.restrict disk] fun x => c ‖plane.symm x‖ • axisField 0 x) :
    ‖val disk w - val disk solid‖^2 ≤ Real.pi * (1 - (1 - 2 / (n : ℝ))^2) := by
  have hd := disk_domain.isOpen.measurableSet
  have hf : volume disk ≠ ⊤ := disk_domain.bounded.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict disk) := isFiniteMeasure_restrict.mpr hf
  have hc := (Shifts.disk_open 0 (core n)).measurableSet
  have hi : Shifts.disk 0 (core n) ⊆ disk := by
    obtain ⟨ha,hab,hb⟩ := radii hn
    rw [disk_eq]
    intro x hx
    exact closed_inside 0 ha (hab.trans hb)
      (show Profile.sq (x-0) ≤ (core n)^2 from (show Profile.sq (x-0) < (core n)^2 from hx).le)
  let D := disk \ Shifts.disk 0 (core n)
  have hD : MeasurableSet D := hd.diff hc
  rw [Lp.norm_sq_eq_integral_norm_sq]
  calc
    _ ≤ ∫ x in disk, D.indicator (fun _ => (1 : ℝ)) x := by
      apply integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by norm_num))
        ((integrable_const _).indicator hD)
      filter_upwards [ae_restrict_mem hd, Lp.coeFn_sub (val disk w) (val disk solid),
        hv,solid_value] with x hx he hw hs
      rw [he,Pi.sub_apply,hw,hs]
      exact annulus_point hn hχ hx
    _ = _ := by
      rw [integral_indicator hD,setIntegral_const,smul_eq_mul,mul_one,
        measureReal_restrict_apply hD,
        inter_eq_self_of_subset_left (show D ⊆ disk from sdiff_subset),
        measureReal_sdiff hi hc hf,disk_area,area (radii hn).1]
      unfold core
      ring

theorem annulus_bound (hn : 3 ≤ n) :
    ‖val disk (truncated n) - val disk solid‖^2 ≤ Real.pi * (1 - (1 - 2 / (n : ℝ))^2) :=
  radial_bound hn (cutoff_spec hn)
    ((truncated_value hn).trans (Eventually.of_forall (spin_formula n)))

theorem annulus_limit : Tendsto (fun n : ℕ => Real.pi * (1 - (1 - 2 / (n : ℝ))^2))
    atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (2 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using (((h.const_sub 1).pow 2).const_sub 1).const_mul Real.pi

theorem strong_of_bound {w : ℕ → X disk}
    (hw : ∀ n : ℕ, 3 ≤ n → ‖val disk (w n) - val disk solid‖^2 ≤
      Real.pi * (1 - (1 - 2 / (n : ℝ))^2)) :
    Tendsto (fun n => val disk (w n)) atTop (𝓝 (val disk solid)) := by
  have h : Tendsto (fun n => ‖val disk (w n) - val disk solid‖^2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
      ((eventually_ge_atTop 3).mono fun n hn => hw n hn) annulus_limit
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt

theorem radial_sequence (c : ℕ → ℝ → ℝ) (hc : ∀ n, 3 ≤ n → IsCutoff n (c n)) :
    ∃ w : ℕ → X disk, Tendsto (fun n => val disk (w n)) atTop (𝓝 (val disk solid)) ∧
      ∀ n, 3 ≤ n → circulation (w n) = 0 ∧
        (⇑(val disk (w n)) =ᵐ[volume.restrict disk] fun x => c n ‖plane.symm x‖ • axisField 0 x) ∧
        ‖val disk (w n) - val disk solid‖^2 ≤ Real.pi * (1 - (1 - 2 / (n : ℝ))^2) := by
  have hj (n : ℕ) : ∃ w : X disk, 3 ≤ n → circulation w = 0 ∧
      ⇑(val disk w) =ᵐ[volume.restrict disk] fun x => c n ‖plane.symm x‖ • axisField 0 x := by
    by_cases hn : 3 ≤ n
    · obtain ⟨w,hw⟩ := radial_jet hn (hc n hn)
      exact ⟨w,fun _ => hw⟩
    · exact ⟨0,fun h => (hn h).elim⟩
  choose w hw using hj
  have he (n : ℕ) (hn : 3 ≤ n) := radial_bound hn (hc n hn) (hw n hn).2
  exact ⟨w,strong_of_bound he,fun n hn => ⟨(hw n hn).1,(hw n hn).2,he n hn⟩⟩

theorem strong_L2 : Tendsto (fun n => val disk (truncated n)) atTop (𝓝 (val disk solid)) :=
  strong_of_bound (fun _ => annulus_bound)

theorem strong_energy :
    Tendsto (fun n => energy disk (truncated n)) atTop (𝓝 (energy disk solid)) :=
  tendsto_subtype_rng.mpr strong_L2

theorem circulation_linear :
    ∃ L : X disk →L[ℝ] ℝ, ∀ x, L x = circulation x :=
  ⟨observe disk_domain mass,mass_identity disk_domain⟩

theorem discontinuous :
    ¬Tendsto (fun n => circulation (truncated n)) atTop (𝓝 (circulation solid)) := by
  intro h
  have he : circulation solid = 0 := tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds
    ((eventually_ge_atTop 3).mono fun _ hn => truncated_circulation hn)
  rw [solid_circulation] at he
  exact (mul_pos two_pos Real.pi_pos).ne' he

/-- Even continuity at the solid rotation is impossible for an extension to the energy space. -/
theorem no_extension (L : Solenoidal disk → ℝ)
    (h : ∀ x, L (energy disk x) = circulation x) : ¬ContinuousAt L (energy disk solid) := by
  intro hc
  apply discontinuous
  simpa only [Function.comp_def,h] using hc.tendsto.comp strong_energy

end SingleControl.CirculationDelay
