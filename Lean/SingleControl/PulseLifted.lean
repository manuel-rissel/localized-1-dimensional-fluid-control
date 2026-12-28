module

public import SingleControl.PulseTotal
public import Boundary.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar energy after lifting the background trace

On a translated time interval the homogeneous unknown is U. Its flux
contains transport by a solenoidal multiplier, diffusion, the background
flux F and the additional packet flux J. A scalar source is expressed by
the gradient of its weak Dirichlet potential.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.SlotEnergy
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {Ω : Set Plane}

def Law (U : Scalar Ω) (G A F J : H Ω) (d B : ℝ) :=
  ∃ D : Scalar Ω →L[ℝ] H Ω, DriftMultiplier D ∧
    ∃ r ψ : Scalar Ω, ∃ W : H Ω, WeakPoisson r ψ W ∧
      ‖r‖ ≤ d+B*‖U‖ ∧ A = D U - G + F + J - W

/-- Direct decomposition for the nonlinear velocity. The transport flux
can include the velocity reconstructed from the physical vorticity.
Only its energy cancellation is used. R contains the time derivative
and transport of the smooth background lift. -/
def TransportLaw (U : Scalar Ω) (G A F J : H Ω) (d B : ℝ) :=
  ∃ V R : H Ω, ⟪G,V⟫_ℝ = 0 ∧ |⟪G,R⟫_ℝ| ≤ ‖U‖*(d+B*‖U‖) ∧ A = V-G+F+J+R

structure Lifted (T B : ℝ) (z U : ℝ → Scalar Ω) (G A F J : ℝ → H Ω) (d : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ B
  cont : ContinuousOn U (Icc 0 T)
  old : ContinuousOn z (Icc 0 T)
  lift : ∀ t ∈ Icc 0 T, ‖z t-U t‖ ≤ B
  flux : MemLp A 2 (volume.restrict (Icc 0 T))
  diff : MemLp G 2 (volume.restrict (Icc 0 T))
  graph : ∀ᵐ t ∂volume.restrict (Icc 0 T), DirichletGraph (U t) (G t)
  motion : WeakFlux T U A
  law : ∀ᵐ t ∂volume.restrict (Icc 0 T), Law (U t) (G t) (A t) (F t) (J t) (d t) B ∨
    TransportLaw (U t) (G t) (A t) (F t) (J t) (d t) B
  input : MemLp F 2 (volume.restrict (Icc 0 T))
  force : (∫ t in Icc 0 T, ‖F t‖^2) ≤ B
  extra : MemLp J 2 (volume.restrict (Icc 0 T))
  decay : IntegrableOn d (Icc 0 T)
  positive : ∀ t ∈ Icc 0 T, 0 ≤ d t
  cost : (∫ t in Icc 0 T, d t) ≤ B

lemma Law.power {U : Scalar Ω} {G A F J : H Ω} {d B M : ℝ}
    (h : Law U G A F J d B) (hg : DirichletGraph U G)
    (hB : 0 ≤ B) (hm : ‖U‖ ≤ M) :
    2*⟪G,A⟫_ℝ ≤ 2*‖F‖^2+2*‖J‖^2+2*M*d+2*B*M^2 := by
  obtain ⟨D,hD,r,ψ,W,hw,hr,rfl⟩ := h
  rw [inner_sub_right,inner_add_right,inner_add_right,inner_sub_right,hD.cancel hg,
    real_inner_self_eq_norm_sq,hg.energy_test hw]
  have hm' := (norm_nonneg U).trans hm
  have he : ⟪U,r⟫_ℝ ≤ M*(d+B*M) := by
    have h₁ := norm_inner_le_norm (𝕜 := ℝ) U r
    rw [Real.norm_eq_abs] at h₁
    exact (le_abs_self _).trans (h₁.trans
      (mul_le_mul hm (hr.trans (add_le_add_right (mul_le_mul_of_nonneg_left hm hB) _))
        (norm_nonneg r) hm'))
  have hf := sq_nonneg ‖G-(2:ℝ) • F‖
  have hj := sq_nonneg ‖G-(2:ℝ) • J‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hf hj
  linarith [sq_nonneg ‖G‖]

lemma TransportLaw.power {U : Scalar Ω} {G A F J : H Ω} {d B M : ℝ}
    (h : TransportLaw U G A F J d B) (hd : 0 ≤ d)
    (hB : 0 ≤ B) (hm : ‖U‖ ≤ M) :
    2*⟪G,A⟫_ℝ ≤ 2*‖F‖^2+2*‖J‖^2+2*M*d+2*B*M^2 := by
  obtain ⟨V,R,hv,hr,rfl⟩ := h
  rw [inner_add_right,inner_add_right,inner_add_right,inner_sub_right,hv,
    real_inner_self_eq_norm_sq]
  have he : ⟪G,R⟫_ℝ ≤ M*(d+B*M) :=
    (le_abs_self _).trans (hr.trans
      (mul_le_mul hm (add_le_add_right (mul_le_mul_of_nonneg_left hm hB) _)
        (by positivity) ((norm_nonneg U).trans hm)))
  have hf := sq_nonneg ‖G-(2:ℝ) • F‖
  have hj := sq_nonneg ‖G-(2:ℝ) • J‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hf hj
  linarith [sq_nonneg ‖G‖]

variable {T B M s t : ℝ} {z U : ℝ → Scalar Ω} {G A F J : ℝ → H Ω} {d : ℝ → ℝ}

namespace Lifted
variable (h : Lifted T B z U G A F J d)
include h

private lemma energy_integrable :
    IntegrableOn (fun t => ⟪G t,A t⟫_ℝ) (Icc 0 T) := by
  refine (h.diff.norm.integrable_mul h.flux.norm).mono'
    (h.diff.aestronglyMeasurable.inner h.flux.aestronglyMeasurable)
    (Eventually.of_forall fun t => norm_inner_le_norm _ _)

lemma increment (hs : s ∈ Icc 0 T) (ht : t ∈ Icc s T) :
    ‖U t‖^2 - ‖U s‖^2 = ∫ r in Icc s t, 2*⟪G r,A r⟫_ℝ := by
  have ht' : t ∈ Icc 0 T := ⟨hs.1.trans ht.1,ht.2⟩
  have h₁ := h.motion.chain h.cont h.flux h.diff h.graph hs
  have h₂ := h.motion.chain h.cont h.flux h.diff h.graph ht'
  have hi := h.energy_integrable
  have he := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (hi.mono_set (Icc_subset_Icc_right hs.2)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hi.mono_set (Icc_subset_Icc hs.1 ht.2)))
  rw [integral_const_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1]
  linarith

lemma increase (hs : s ∈ Icc 0 T) (ht : t ∈ Icc s T)
    (hm : ∀ r ∈ Icc s T, ‖U r‖ ≤ M) :
    ‖U t‖^2 - ‖U s‖^2 ≤ 2*B + 2*(∫ r in Icc 0 T, ‖J r‖^2) + 2*M*B + 2*B*M^2*T := by
  have hM := (norm_nonneg _).trans (hm t ht)
  have hB := h.nonneg
  have ht₀ := hs.1.trans ht.1
  have hT := ht₀.trans ht.2
  let Q := fun r => 2*‖F r‖^2+2*‖J r‖^2+2*M*d r+2*B*M^2
  have hF : IntegrableOn (fun r => 2*‖F r‖^2) (Icc 0 T) :=
    (h.input.integrable_norm_pow (by norm_num)).const_mul _
  have hJ : IntegrableOn (fun r => 2*‖J r‖^2) (Icc 0 T) :=
    (h.extra.integrable_norm_pow (by norm_num)).const_mul _
  have hd := h.decay.const_mul (2*M)
  have hc : IntegrableOn (fun _ => 2*B*M^2) (Icc 0 T) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hq : IntegrableOn Q (Icc 0 T) := ((hF.add hJ).add hd).add hc
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs.1 ht.2
  rw [h.increment hs ht]
  refine (setIntegral_mono_ae_restrict
    ((h.energy_integrable.mono_set hsub).const_mul _) (hq.mono_set hsub) ?_).trans
    ((setIntegral_mono_set hq ?_ (Eventually.of_forall (fun _ => @hsub _))).trans ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset hsub h.law,
      ae_restrict_of_ae_restrict_of_subset hsub h.graph] with r hr hl hg
    have hr' := hm _ (Icc_subset_Icc_right ht.2 hr)
    exact hl.elim (fun he => he.power hg hB hr')
      (fun he => he.power (h.positive _ (hsub hr)) hB hr')
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hp := h.positive r hr
    change 0 ≤ Q r
    unfold Q
    positivity
  · have hm' := mul_le_mul_of_nonneg_left h.cost (show 0 ≤ 2*M by positivity)
    have hfj : IntegrableOn (fun r => 2*‖F r‖^2+2*‖J r‖^2) (Icc 0 T) := hF.add hJ
    have hfjd : IntegrableOn (fun r => 2*‖F r‖^2+2*‖J r‖^2+2*M*d r) (Icc 0 T) :=
      hfj.add hd
    unfold Q
    rw [integral_add hfjd hc,integral_add hfj hd,integral_add hF hJ,
      integral_const_mul,integral_const_mul,integral_const_mul,setIntegral_const,
      volume_real_Icc,sub_zero,max_eq_left hT,smul_eq_mul]
    linarith [h.force]

end Lifted
end SingleControl.Pulse.Cartesian.SlotEnergy
