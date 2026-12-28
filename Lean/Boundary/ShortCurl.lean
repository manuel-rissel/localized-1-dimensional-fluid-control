module

public import Boundary.FinalInterval
public import Boundary.RestrictCurl
public import Boundary.CurlDifference
public import Boundary.CurlTrace
public import Boundary.AdvectiveBound

/-!
# Comparison with a fixed unforced reference

Start one unforced solution from the prescribed strong datum on the
entire time interval. Uniqueness identifies every shorter unforced
solution with its restriction. The vorticity of the same reference
therefore controls the fourth-power integral for every length of the
terminal interval. Only the other trajectory carries the shifted force.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.Free
open Set Spatial MeasureTheory Filter
open scoped Topology

variable {Ω Γ : Set Plane} {ν T Δ : ℝ} {F : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

set_option maxHeartbeats 900000 in
private theorem unforced_reference (h : Domain Ω Γ) (hν : 0 < ν)
    (he : StrongEvolution Ω ν) (hT : 0 < T) (x : X Ω) :
    ∃ (Q : ℝ → X Ω) (C : ℝ), 0 ≤ C ∧ Tendsto Q (𝓝[>] 0) (𝓝 x) ∧
      ∀ d : ℝ, 0 < d → d ≤ T → ∀ b : EnergyVelocity Ω ν d (val Ω x) (fun _ => 0),
        val Ω (Q d) = b.U d ∧ ∃ q : CurlPath b,
          MemLp (fun t => (scalarFour (q.z t))^2) 2 (volume.restrict (Ioo 0 d)) ∧
          (∫ t in Ioo 0 d, ((scalarFour (q.z t))^2)^2) ≤ C := by
  obtain ⟨u⟩ := h.exists_energy_velocity hT hν (val Ω x) (val_mem Ω x)
    (fun _ => 0) (memLp_const _)
  obtain ⟨p⟩ := he T hT x _ (memLp_const _) u
  let Q (t : ℝ) := reconstruction h.curl_bijective (p.z t)
  have hc : ContinuousOn Q (Icc 0 T) :=
    (reconstruction h.curl_bijective).continuous.comp_continuousOn p.continuous
  have h0 : Q 0 = x := val_injective h.isOpen ((p.recover h 0 ⟨le_rfl,hT.le⟩).trans u.initial)
  let Z (t : ℝ) := (scalarFour (p.z t))^2
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn p.continuous
  have hZ : MemLp Z 2 τ := by
    apply scalar_four_memLp (B := M^2)
      (p.continuous.aestronglyMeasurable measurableSet_Icc) p.dissipation p.gradient
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact pow_le_pow_left₀ (norm_nonneg _) (hM t ht) 2
  have hi := (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).mp hZ
  refine ⟨Q,(∫ t in Icc 0 T, (Z t)^2),integral_nonneg (fun _ => sq_nonneg _),?_,?_⟩
  · rw [← h0]
    exact (hc 0 ⟨le_rfl,hT.le⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hT))
  intro d hd hdT b
  obtain ⟨u',hU,_,_⟩ := p.restrict_time hdT
  have heq := (u'.unique b h hν (memLp_const _)).1
  have hval (t : ℝ) (ht : t ∈ Icc 0 d) : val Ω (Q t) = b.U t := by
    rw [← heq ht,hU]
    exact p.recover h t (Icc_subset_Icc_right hdT ht)
  obtain ⟨q⟩ := he d hd x _ (memLp_const _) b
  have hz (t : ℝ) (ht : t ∈ Icc 0 d) : p.z t = q.z t :=
    (curl_reconstruction h.curl_bijective (p.z t)).symm.trans
      (q.value t ht (Q t) (hval t ht))
  have ha : Z =ᵐ[volume.restrict (Ioo 0 d)] (fun t => (scalarFour (q.z t))^2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact congrArg (fun z => (scalarFour z)^2) (hz t (mem_Icc_of_Ioo ht))
  have hm := Measure.restrict_mono_set (volume : Measure ℝ)
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hdT) : Ioo 0 d ⊆ Icc 0 T)
  refine ⟨hval d ⟨hd.le,le_rfl⟩,q,(hZ.mono_measure hm).ae_eq ha,?_⟩
  refine le_trans ?_ (integral_mono_measure hm (Eventually.of_forall (fun _ => sq_nonneg _)) hi)
  exact (integral_congr_ae (ha.mono (fun _ ht => congrArg (fun r : ℝ => r^2) ht))).symm.le

set_option maxHeartbeats 1000000 in
/-- A strong initial datum admits the short-time comparison with the
same unforced reference for every allowed terminal interval. -/
theorem short_curl (h : Domain Ω Γ) (hν : 0 < ν) (he : StrongEvolution Ω ν)
    (hΔ : 0 < Δ) (hT : Δ < T) (hf : MemLp F 2 τ)
    {S : ℝ → Solenoidal Ω → X Ω}
    (hS : ∀ d ∈ Ioo 0 Δ, ∀ x : Solenoidal Ω,
      ∀ a : EnergyVelocity Ω ν d x.val (fun t => F (T-d+t)), val Ω (S d x) = a.U d) :
    ShortCurl ν T Δ F S := by
  obtain ⟨K,⟨l⟩⟩ := h.velocity_interpolation
  intro x
  obtain ⟨Q,C,hC,hQ,href⟩ := unforced_reference h hν he (hΔ.trans hT) x
  refine ⟨Q,C,curlConstant Ω K ν,hC,hQ,?_⟩
  intro d hd b
  have hdT := (hd.2.trans hT).le
  obtain ⟨hval,q,hZ,hb⟩ := href d hd.1 hdT b
  refine ⟨hval,fun t => (scalarFour (q.z t))^2,hZ,
    Eventually.of_forall (fun _ => sq_nonneg _),hb,?_⟩
  intro y _ a
  have hf' := shift_force hf hd.1.le hdT
  obtain ⟨p⟩ := he d hd.1 y _ hf' a
  have h₀ : (0:ℝ) ∈ Icc 0 d := ⟨le_rfl,hd.1.le⟩
  have h₁ : d ∈ Icc 0 d := ⟨hd.1.le,le_rfl⟩
  have hcomp := p.difference q h l hν hf' (memLp_const _) 0 h₀
  have hwork : (∫ t in Ioo 0 d, ‖F (T-d+t) - (0 : H Ω)‖^2) =
      ∫ t in T-d..T, ‖F t‖^2 := by
    simp only [sub_zero]
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hd.1.le,
      shift_work hf hd.1.le hdT]
  rw [hwork,← p.value 0 h₀ y a.initial.symm,← q.value 0 h₀ x b.initial.symm] at hcomp
  rw [map_sub,p.value d h₁ (S d (tangent y)) (hS d hd (tangent y) a),
    q.value d h₁ (Q d) hval,map_sub]
  exact hcomp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (le_add_of_nonneg_left (sq_nonneg _)) le_rfl) (curlConstant_nonneg _ _ _)))

end LocalizedBoundary.Free
