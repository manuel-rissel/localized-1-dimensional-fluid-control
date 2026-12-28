module
public import SingleControl.UniformPeriodicScale

/-! # Positive-time compactness and Lipschitz dependence with uncertain physical data -/

@[expose] public noncomputable section
namespace SingleControl.UniformPeriodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.ForcedEvolution (phase)
open ControlFoundations.PhysicalObservations (realization realization_realize physical)
open PhysicalPhaseSpace (smoothStates solenoidalFields mem_smoothStates_iff)
open RealSmoothSobolev (SmoothField realize smooth periodic)
open TorusSobolev (Sobolev)
open UniformReturn
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
open PhysicalForcedReference (Reference field)
open EnergyApproximation (velocity drive memLp_data memLp_family)
open Planar.Periodic (order_one_unique order_one_data energy_existence)
variable {ν T R B M t d a b l L : ℝ} {x y : L2} {f g u v : ℝ → L2}

variable {S : ℝ}

theorem scaled_cost (hl : 0 < l) (hν : ν ∈ Icc l L) (hc : cost T f ≤ R) :
    (ν⁻¹)^4 * (ν * cost T f) ≤ (l⁻¹)^4 * (L * R) := by
  have h := hl.trans_le hν.1
  have h0 : 0 ≤ cost T f := integral_nonneg fun _ => sq_nonneg _
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by simpa only [one_div] using one_div_le_one_div_of_le hl hν.1) 4)
    (mul_le_mul hν.2 hc h0 (h.le.trans hν.2)) (mul_nonneg h.le h0) (by positivity)

theorem scaled_initial (hl : 0 < l) (hν : ν ∈ Icc l L) (hx : ‖x‖ ≤ M) :
    ‖ν⁻¹ • x‖ ≤ l⁻¹ * M := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hl.trans_le hν.1))]
  exact mul_le_mul (by simpa only [one_div] using one_div_le_one_div_of_le hl hν.1)
    hx (norm_nonneg _) (by positivity)

theorem compact_delay (hl : 0 < l) (hle : l ≤ L) (ha : a ∈ Ioc 0 T) (M R : ℝ) :
    ∃ K : Set X, IsCompact K ∧
      ∀ {ν S x f u}, ν ∈ Icc l L → 0 < S → S ≤ T → Input S f → ‖x‖ ≤ M →
      cost S f ≤ R → Solution ν S x f u →
      ∀ t ∈ Icc a S, ∃ z ∈ K, view z = u t := by
  have hT := ha.1.trans_le ha.2
  have hd : l*a ∈ Ioc 0 (L*T) :=
    ⟨mul_pos hl ha.1,mul_le_mul hle ha.2 ha.1.le (hl.le.trans hle)⟩
  obtain ⟨K,hK,h⟩ := fixed_compact zero_lt_one (mul_pos (hl.trans_le hle) hT) hd
    (l⁻¹ * M) ((l⁻¹)^4 * (L * R))
  let j := fun p : ℝ × X => p.1 • p.2
  refine ⟨_,((isCompact_Icc (a := l) (b := L)).prod hK).image (show Continuous j from
    continuous_fst.smul continuous_snd),?_⟩
  intro ν S x f u hν hS ht hf hx hc hu t hs
  have hν' := hl.trans_le hν.1
  have hD := mul_le_mul hν.2 ht hS.le (hl.le.trans hle)
  obtain ⟨g,hg,hc',hs'⟩ := normal_form hf hS hν' hD
  obtain ⟨v,hv,he⟩ := hs' hu
  have hts : ν*t ∈ Icc (l*a) (L*T) :=
    ⟨mul_le_mul hν.1 hs.1 ha.1.le hν'.le,(mul_le_mul_of_nonneg_left hs.2 hν'.le).trans hD⟩
  obtain ⟨w,hw,hw'⟩ := h hg (scaled_initial hl hν hx)
    (hc'.trans (scaled_cost hl hν hc)) hv _ hts
  refine ⟨ν • w,⟨(ν,w),⟨hν,hw⟩,rfl⟩,?_⟩
  rw [map_smul,hw',he t (Icc_subset_Icc_left ha.1.le hs)]

theorem uniform_bound (hl : 0 < l) (hle : l ≤ L) (hT : 0 < T) (M R : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ν S x y f u v}, ν ∈ Icc l L → 0 < S → S ≤ T → Input S f →
      ‖x‖ ≤ M → cost S f ≤ R → Solution ν S x f u → Solution ν S y f v →
      ∀ t ∈ Icc 0 S, dist (u t) (v t) ≤ C * dist x y := by
  obtain ⟨C,hC,h⟩ := fixed_uniform zero_lt_one (mul_pos (hl.trans_le hle) hT)
    (l⁻¹ * M) ((l⁻¹)^4 * (L * R))
  refine ⟨C,hC,?_⟩
  intro ν S x y f u v hν hS ht hf hx hc hu hv t hs
  have hν' := hl.trans_le hν.1
  have hD := mul_le_mul hν.2 ht hS.le (hl.le.trans hle)
  obtain ⟨g,hg,hc',hs'⟩ := normal_form hf hS hν' hD
  obtain ⟨U,hU,eU⟩ := hs' hu
  obtain ⟨V,hV,eV⟩ := hs' hv
  have hw := h hg (scaled_initial hl hν hx) (hc'.trans (scaled_cost hl hν hc)) hU hV
    _ (TorusEvolution.scaled_time hν' hD hs)
  rw [eU t hs,eV t hs,dist_smul₀,Real.norm_eq_abs,abs_of_pos hν']
  apply (mul_le_mul_of_nonneg_left hw hν'.le).trans_eq
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hν'),mul_left_comm,
    mul_inv_cancel_left₀ hν'.ne']

end SingleControl.UniformPeriodic
