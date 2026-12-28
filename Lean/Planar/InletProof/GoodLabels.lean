module

public import Planar.InletProof.Transversality
public import Boundary.Program

/-! # Regular labels and their images under the entrance coordinates -/

@[expose] public noncomputable section
namespace Planar.InletProof
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable [pair : GatePair]

def Saturating : Prop :=
  InjOn GatePair.ratio (Ioo 1 2) ∧ tsupport GatePair.trace = Icc 1 2

def good : Set ℝ :=
  (Ioo 1 2 ∩ GatePair.trace ⁻¹' {0}ᶜ) ∩ deriv GatePair.ratio ⁻¹' {0}ᶜ

theorem ratio_smooth : ContDiffOn ℝ ∞ GatePair.ratio (Ioo 1 2) := by
  have he : EqOn GatePair.ratio (fun y => -GatePair.second.q y / GatePair.f y) (Ioo 1 2) := by
    intro y hy
    dsimp only
    rw [GatePair.second.q_in _ hy,neg_neg,mul_div_cancel_right₀ _
      (GatePair.f_pos _ hy).ne']
    rfl
  exact (GatePair.second.q_smooth.neg.contDiffOn.div GatePair.f_smooth.contDiffOn
    (fun y hy => (GatePair.f_pos y hy).ne')).congr he

theorem good_open : IsOpen good := by
  have hd := ratio_smooth.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)
  have h₁ : IsOpen (Ioo (1:ℝ) 2 ∩ GatePair.trace ⁻¹' {0}ᶜ) :=
    isOpen_Ioo.inter (isClosed_singleton.isOpen_compl.preimage GatePair.trace_smooth.continuous)
  exact open_locus h₁ (hd.continuousOn.mono inter_subset_left) isClosed_singleton.isOpen_compl

theorem good_dense_inlet (h : Saturating) : Ioo (1:ℝ) 2 ⊆ closure good := by
  intro y hy
  apply mem_closure_iff_nhds.mpr
  intro V hv
  have hz : y ∈ closure (Function.support GatePair.trace) := by
    change y ∈ tsupport GatePair.trace
    rw [h.2]
    exact Ioo_subset_Icc_self hy
  obtain ⟨O,hO,ho,hyO⟩ := mem_nhds_iff.mp hv
  obtain ⟨z,⟨hzO,hzI⟩,hz⟩ := mem_closure_iff_nhds.mp hz (O ∩ Ioo 1 2)
    ((ho.inter isOpen_Ioo).mem_nhds ⟨hyO,hy⟩)
  have hm : O ∩ (Ioo (1:ℝ) 2 ∩ GatePair.trace ⁻¹' {0}ᶜ) ∈ 𝓝 z :=
    inter_mem (ho.mem_nhds hzO) (inter_mem (isOpen_Ioo.mem_nhds hzI)
      (GatePair.trace_smooth.continuous.continuousAt
        (isClosed_singleton.isOpen_compl.mem_nhds hz)))
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hm
  obtain ⟨w,hzw,hwb⟩ := exists_between hab.2
  have hi : Icc z w ⊆ Ioo (1:ℝ) 2 :=
    fun t ht => (hsub ⟨hab.1.trans_le ht.1,ht.2.trans_lt hwb⟩).2.1
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ (deriv GatePair.ratio) hzw
    (ratio_smooth.continuousOn.mono hi) (fun x hx =>
      ((ratio_smooth.contDiffAt (isOpen_Ioo.mem_nhds (hi (Ioo_subset_Icc_self hx)))).differentiableAt (by simp)).hasDerivAt)
  have hh := hsub (show t ∈ Ioo a b from ⟨hab.1.trans ht.1,ht.2.trans hwb⟩)
  refine ⟨t,hO hh.1,hh.2,?_⟩
  change deriv GatePair.ratio t ≠ 0
  rw [he]
  exact div_ne_zero (sub_ne_zero.mpr (fun e => hzw.ne
    (h.1 hzI (hi (right_mem_Icc.mpr hzw.le)) e.symm))) (sub_ne_zero.mpr hzw.ne')

variable {c : Chart Ω Γ}

def accessible (flow : SteadyFlow c) :=
  Ω ∩ (fun z => (Function.invFunOn (Transit.entrance flow.Φ c.ξ) flow.region z).2) ⁻¹' good

theorem accessible_data (dom : Domain Ω Γ) (flow : SteadyFlow c) (h : Saturating) :
    IsOpen (accessible flow) ∧ Transverse Ω (accessible flow) := by
  obtain ⟨hu,hb,_⟩ := flow.coordinates dom.isOpen dom.bounded.isCompact_closure dom.nonempty
  have hi := Transit.smooth_inverse hu hb flow.smooth flow.nonsingular
  refine ⟨open_locus dom.isOpen hi.snd.continuousOn good_open,
    transverse_of_label dom.isOpen hi.snd ?_
      (inverse_label dom.isOpen hu flow.smooth hb hi)⟩
  intro x hx
  exact good_dense_inlet h (hb.surjOn.mapsTo_invFunOn hx).2.1

end Planar.InletProof
