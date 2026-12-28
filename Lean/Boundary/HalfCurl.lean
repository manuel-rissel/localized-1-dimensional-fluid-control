module

public import Boundary.PositiveCurl
public import Boundary.CurlDifference
public import Boundary.AdvectiveBound
public import Boundary.FinalInterval
public import Boundary.ShiftMixed

/-!
# Comparing terminal curls for a common force

The reference vorticity has the required fourth-power bound on the
second half of the interval. Restart both trajectories at an almost
arbitrary time in that half. Their forces cancel in the difference
estimate. Enlarging the remaining integral to the whole second half
gives an estimate independent of the restart time.
-/

@[expose] public section
namespace LocalizedBoundary.Free
open Set Spatial MeasureTheory Filter
variable {Ω Γ : Set Plane} {ν T Δ d : ℝ} {F : ℝ → H Ω}

private theorem second_half_bound {x : H Ω} (b : EnergyVelocity Ω ν d x F)
    (h : Domain Ω Γ) (he : StrongEvolution Ω ν)
    (hf : MemLp F 2 (volume.restrict (Icc 0 d))) (hd : 0 < d) :
    MemLp (fun t => (scalarFour (curl Ω (b.w t)))^2) 2 (volume.restrict (Ioo (d/2) d)) := by
  obtain ⟨p⟩ := b.positive h he hf
    (show d/2 ∈ Ioc 0 d from ⟨half_pos hd, (half_lt_self hd).le⟩)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn p.continuous
  have hm := scalar_four_memLp (B := M^2)
    (p.continuous.aestronglyMeasurable measurableSet_Icc) p.dissipation p.gradient
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht =>
      pow_le_pow_left₀ (norm_nonneg _) (hM t ht) 2)
  refine (hm.mono_measure (Measure.restrict_mono_set _ Ioo_subset_Icc_self)).ae_eq ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self p.agrees] with t ht
  rw [ht]

set_option maxHeartbeats 1200000 in
theorem half_curl (h : Domain Ω Γ) (hν : 0 < ν) (he : StrongEvolution Ω ν)
    (hT : Δ < T) (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    {S : ℝ → Solenoidal Ω → X Ω}
    (hS : ∀ d ∈ Ioo 0 Δ, ∀ x : Solenoidal Ω,
      ∀ a : EnergyVelocity Ω ν d x.val (fun t => F (T-d+t)), val Ω (S d x) = a.U d) :
    HalfCurl ν T Δ F S := by
  obtain ⟨K,⟨l⟩⟩ := h.velocity_interpolation
  intro d hd x b
  have hf' := shift_force hf hd.1.le (hd.2.trans hT).le
  have hZ := second_half_bound b h he hf' hd.1
  refine ⟨_,curlConstant Ω K ν,hZ,Eventually.of_forall (fun _ => sq_nonneg _),?_⟩
  intro y _ a
  have hsub : Ioo (d/2) d ⊆ Icc 0 d :=
    fun _ ht => ⟨(half_pos hd.1).le.trans ht.1.le,ht.2.le⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae_restrict_of_subset hsub a.agrees,
    ae_restrict_of_ae_restrict_of_subset hsub b.agrees] with s hs has hbs
  have hs' : s ∈ Ico 0 d := ⟨(hsub hs).1,hs.2⟩
  obtain ⟨a',hUa,hwa,⟨p⟩⟩ := a.after h he hf' hs' (a.w s) has.symm
  obtain ⟨b',hUb,hwb,⟨q⟩⟩ := b.after h he hf' hs' (b.w s) hbs.symm
  have hF : MemLp (fun r => F (T-d+(s+r))) 2 (volume.restrict (Icc 0 (d-s))) :=
    (hf'.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_left hs'.1))).comp_measurePreserving
      (EnergyVelocity.restart_measure s d)
  have h₀ : (0:ℝ) ∈ Icc 0 (d-s) := ⟨le_rfl,sub_nonneg.mpr hs.2.le⟩
  have h₁ : d-s ∈ Icc 0 (d-s) := ⟨h₀.2,le_rfl⟩
  have hp₀ := p.value 0 h₀ (a.w s) (has.symm.trans a'.initial.symm)
  have hq₀ := q.value 0 h₀ (b.w s) (hbs.symm.trans b'.initial.symm)
  have hp₁ := p.value (d-s) h₁ (S d y) (by simpa only [hUa,add_sub_cancel] using hS d hd y a)
  have hq₁ := q.value (d-s) h₁ (S d x) (by simpa only [hUb,add_sub_cancel] using hS d hd x b)
  have hb := p.difference q h l hν hF hF 0 h₀
  simp only [sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),integral_zero,zero_add,
    hwa,hwb] at hb
  rw [map_sub,Pi.sub_apply,map_sub,hp₁,hq₁,hp₀,hq₀]
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (shift_mixed a b s hs q hwb hZ) (curlConstant_nonneg Ω K ν)))

end LocalizedBoundary.Free
