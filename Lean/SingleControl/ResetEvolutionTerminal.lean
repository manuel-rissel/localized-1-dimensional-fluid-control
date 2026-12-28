module
public import SingleControl.ResetEvolutionDelay

/-! # Uniform ideal reset from energy velocities -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
variable {Ω Γ : Set Plane} {ν a b s t δ M : ℝ} {q e : Scalar Ω} {F : ℝ → H Ω}
  {z : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B : Scalar Ω →L[ℝ] H Ω}


variable {x : H Ω} {ε R K c : ℝ}

/-- An exact reset experiment with free delay a, total time b and n
equal mesh intervals. The physical body force keeps its original clock. -/
def Experiment (ν a b : ℝ) (n : ℕ) (x : H Ω) (F : ℝ → H Ω) (e : Scalar Ω)
    (B : Scalar Ω →L[ℝ] H Ω) (z : ℝ → Scalar Ω) : Prop :=
  ∃ p : EnergyVelocity Ω ν a x F, ∃ v : X Ω, val Ω v = p.U a ∧
    ∃ G V, Mesh ν ((b-a)/n) (fun t => F (a+t)) (curl Ω v) e B (b-a) z G V

def budget (dom : Domain Ω Γ) (ν a R K : ℝ) :=
  ((R^2 + ν⁻¹ * curlConstant dom ^ 2 * K^2)/ν) / a + ν⁻¹ * K^2 + ν⁻¹ * K^2

theorem delay_budget (dom : Domain Ω Γ) (hν : 0 < ν) (ha : 0 < a) (hab : a < b)
    (f : Drive Ω b) (hf : ‖f‖ ≤ K) (hx : ‖x‖ ≤ R)
    (p : EnergyVelocity Ω ν a x (⇑f)) (v : X Ω) (hv : val Ω v = p.U a) :
    ‖curl Ω v‖^2 + ν⁻¹ * cost (fun t => f (a+t)) 0 (b-a) ≤ budget dom ν a R K := by
  have hf' := (Lp.memLp f).mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hab.le))
  have hmax : cost (⇑f) 0 b ≤ K^2 := by
    rw [full_cost]
    exact pow_le_pow_left₀ (norm_nonneg _) hf 2
  have hl := (cost_mono (Ioo_subset_Ioo_right hab.le) (Lp.memLp f)).trans hmax
  have hr := (cost_mono (Ioo_subset_Ioo_left ha.le) (Lp.memLp f)).trans hmax
  rw [cost_shift (⇑f) a (sub_nonneg.mpr hab.le),add_zero,add_sub_cancel]
  refine add_le_add ((delayed_bound dom hν ha hf' p v hv).trans ?_)
    (mul_le_mul_of_nonneg_left hr (by positivity))
  exact add_le_add (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2)
      (mul_le_mul_of_nonneg_left hl (by positivity))) hν.le) ha.le)
    (mul_le_mul_of_nonneg_left hl (by positivity))

/-- The ideal-mesh part of the reset lemma. The same number of
subintervals works simultaneously for all bounded incoming velocities
and all forces in the given compact family. -/
theorem uniform_reset (dom : Domain Ω Γ) (hν : 0 < ν) (ha : 0 < a) (hab : a < b)
    (he : ∀ᵐ y ∂volume.restrict Ω, e y = c) (hne : e ≠ 0)
    {D : Set (Drive Ω b)} (hc : IsCompact D) (R : ℝ) (hε : 0 < ε) :
    ∃ B : Scalar Ω →L[ℝ] H Ω, Poisson B ∧
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ (f : Drive Ω b), f ∈ D →
      ∀ x ∈ Solenoidal Ω, ‖x‖ ≤ R →
      (∃ z, Experiment ν a b n x (⇑f) e B z) ∧
        ∀ z, Experiment ν a b n x (⇑f) e B z → ‖z (b-a)‖ < ε := by
  obtain ⟨B,_,hB⟩ := weak_poisson_compact dom.isOpen dom.bounded
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
  have hs := sub_pos.mpr hab
  have hM : 0 ≤ budget dom ν a R K := by unfold budget; positivity
  obtain ⟨l,hl,hlb,ht⟩ := compact_drive_tail (ha.trans hab) hc (by positivity : 0 < ν * (ε^2/2))
  let d := min (b-a) l
  have hd := lt_min hs hl
  have hdb : d ≤ b-a := min_le_left _ _
  have hd' : d ≤ l := min_le_right _ _
  refine ⟨B,hB,?_⟩
  filter_upwards [ideal_mesh dom hν he hne hB hM hε hd hdb] with n hn
  refine ⟨hn.1,?_⟩
  intro f hf x hx hx'
  have hf' := (Lp.memLp f).mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hab.le))
  have hshift := Planar.Interior.Passage.shift_force ha.le hab.le le_rfl (Lp.memLp f)
  have hcost : ν⁻¹ * cost (fun t => f (a+t)) (b-a-d) (b-a) ≤ ε^2/2 := by
    rw [cost_shift (⇑f) a (sub_le_self _ hd.le),add_sub_cancel,
      show a + (b-a-d) = b-d by ring]
    apply (inv_mul_le_iff₀ hν).mpr
    have h₀ : 0 ≤ b-l := sub_nonneg.mpr hlb
    exact (cost_mono (Ioo_subset_Ioo_left (sub_le_sub_left hd' b))
      ((Lp.memLp f).mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_left h₀)))).trans
      (ht f hf)
  have htest := fun (p : EnergyVelocity Ω ν a x (⇑f)) (v : X Ω) (hv : val Ω v = p.U a) =>
    hn.2 (curl Ω v) _ hshift (delay_budget dom hν ha hab f (hK f hf) hx' p v hv) hcost
  constructor
  · obtain ⟨p⟩ := dom.exists_energy_velocity ha hν x hx (⇑f) hf'
    obtain ⟨w⟩ := p.positive dom (dom.strong_evolution hν) hf' (right_mem_Ioc.mpr ha)
    obtain ⟨v,hv⟩ := w.strong a (right_mem_Icc.mpr le_rfl)
    obtain ⟨z,G,V,H⟩ := (htest p v hv).1
    exact ⟨z,p,v,hv,G,V,H⟩
  · rintro z ⟨p,v,hv,G,V,H⟩
    exact (htest p v hv).2 z G V H

end SingleControl.Reset
