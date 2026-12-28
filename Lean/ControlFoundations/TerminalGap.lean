module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.FinalInterval
public import ControlFoundations.ForceProjection

/-! # Decomposition on a terminal interval and the existence statement -/

@[expose] public section
noncomputable section
namespace ControlFoundations.TerminalGap

open Set Filter MeasureTheory Registry ForceProjection FinalInterval WeakGluing
open scoped Topology

/-- The time interval can depend on the prescribed force. -/
def Gap (T : ℝ) (f : ℝ → L2) : Prop :=
  ∃ S ∈ Ioo (0 : ℝ) T, ∀ᵐ t ∂volume.restrict (Ioc S T), project (f t) = 0

theorem gap_iff_actuators (T : ℝ) (f : ℝ → L2) (G : Fin 2 → C(Torus,Plane)) :
    Gap T f ↔ ∃ S ∈ Ioo (0 : ℝ) T, ∃ d : Coeff, Admissible T d ∧
      ∀ᵐ t ∂volume.restrict (Ioc S T), project (f t) = project (forcing G d t) := by
  constructor
  · rintro ⟨S,hS,h⟩
    refine ⟨S,hS,0,zero_admissible T,?_⟩
    simpa only [forcing,Pi.zero_apply,zero_smul,Finset.sum_const_zero,map_zero] using h
  rintro ⟨S,hS,d,hd,h⟩
  have hz : ∀ᶠ t in 𝓝[≤] T, ∀ i, d i t = 0 := by
    refine eventually_all.mpr fun i => nhdsWithin_le_nhds ?_
    exact notMem_tsupport_iff_eventuallyEq.mp
      (fun ht : T ∈ tsupport (d i) => (lt_irrefl T) ((hd i).2.2 ht).2)
  obtain ⟨a,ha,hz'⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp hz
  refine ⟨max S a,⟨hS.1.trans_le (le_max_left _ _),max_lt hS.2 ha⟩,?_⟩
  have hsub : Ioc (max S a) T ⊆ Ioc S T := Ioc_subset_Ioc_left (le_max_left _ _)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h,
    ae_restrict_mem measurableSet_Ioc] with t ht ht'
  have he : ∀ i, d i t = 0 := hz' ⟨(le_max_right _ _).trans_lt ht'.1,ht'.2⟩
  simp only [ht,forcing,he,zero_smul,Finset.sum_const_zero,map_zero]

/-- A force which vanishes almost everywhere on a final interval is allowed. -/
theorem of_zero {T S : ℝ} (hS : 0 < S) (hST : S < T) {f : ℝ → L2}
    (hf : ∀ᵐ t ∂volume.restrict (Ioc S T), f t = 0) : Gap T f := by
  refine ⟨S,⟨hS,hST⟩,?_⟩
  filter_upwards [hf] with t ht
  rw [ht,map_zero]

theorem prescribed_prefix {r : ℕ} {S T : ℝ} {f : ℝ → L2}
    (hf : PrescribedForce r T f) (hST : S ≤ T) : PrescribedForce r S f := by
  have hμ := Measure.restrict_mono_set (volume : Measure ℝ)
    (show Icc 0 S ⊆ Icc 0 T from Icc_subset_Icc_right hST)
  exact ⟨⟨hf.1.1.mono_measure hμ,hf.1.2.1.filter_mono (ae_mono hμ),
    hf.1.2.2.mono_measure hμ⟩,hf.2.filter_mono (ae_mono hμ)⟩

theorem decomposition {S T : ℝ} {f : ℝ → L2} (G : Fin 2 → C(Torus,Plane))
    (hf : ∀ᵐ t ∂volume.restrict (Ioc S T), project (f t) = 0) :
    Decomposition S T G f f 0 := by
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hf] with t ht
  intro ht'
  simp only [totalForce,forcing,Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero]
  rcases le_or_gt t S with hl | hl
  · rw [join_left _ _ hl]
  · rw [join_right _ _ hl,Pi.zero_apply,map_zero]
    exact ht ⟨hl,ht'.2⟩

def Existence : Prop :=
  ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ r : ℕ, ∀ f : ℝ → L2, PrescribedForce r T f →
    ∀ x : L2, Velocity x → ∃ u, Solution ν T x f u

end ControlFoundations.TerminalGap
