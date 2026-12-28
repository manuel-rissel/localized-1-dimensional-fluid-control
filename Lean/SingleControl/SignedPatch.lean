module
public import SingleControl.JointWallClear
public import SingleControl.WeightedControl
import Boundary.SmoothCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lifting local inlet availability to arbitrary weighted harmonic traces -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


/-- One patch works for every harmonic source and every real multiplier. -/
def Patch (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (E : Set Plane) :=
  frontier Ω ∩ E ⊆ c.ξ '' Ioo 0 c.L ∧
    ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ →
      (∀ x ∈ frontier Ω, x ∉ E → ψ x = 0) → ∀ a : ℝ,
      ∃ q : ℝ → ℝ, Available dom c Y p.u q ∧ Inlet.Trace c (p.u+q) ∧
        (∃ y, (p.u+q) y ≠ 0) ∧ ∀ y ∈ Ioo 0 c.L, p.u y ^ 2 * q y = a * ψ (c.ξ y)

theorem inlet_nonzero (p : Densities c) {q : ℝ → ℝ}
    (hq : tsupport q ⊆ Ioo 0 c.L) : ∃ y, (p.u+q) y ≠ 0 := by
  have hz : (0:ℝ) ∈ (tsupport q)ᶜ := fun h => (hq h).1.false
  have hi := (isClosed_tsupport q).isOpen_compl.mem_nhds hz
  obtain ⟨y,hy,hy'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT c.pos)).and
    (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds hi))).exists
  refine ⟨y,?_⟩
  rw [Pi.add_apply,image_eq_zero_of_notMem_tsupport hy',add_zero]
  exact (p.in_pos y hy).ne'

theorem patch (h : LocalTraces dom c Y p.u) :
    ∃ E : Set Plane, IsOpen E ∧ (frontier Ω ∩ E).Nonempty ∧ Patch dom p Y E := by
  obtain ⟨U,ho,⟨y,hy⟩,hi,h⟩ := h
  obtain ⟨V,hV,hv,hv',hk⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton ho (singleton_subset_iff.mpr hy)
  obtain ⟨f,hf,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    hV isClosed_singleton hv
  have hs' : tsupport f ⊆ U := by rwa [tsupport,hs]
  have hoff (r) (hr : r ∉ Ioo 0 c.L) : f r = 0 :=
    image_eq_zero_of_notMem_tsupport fun hn => hr (hi (hs' hn))
  obtain ⟨g,hg,_,hw,hz⟩ := Planar.GeneralPulse.trace_extension_compact dom hf hoff
  let E := Function.support g
  have hx : c.ξ y ∈ frontier Ω := c.frontier_mem dom (Or.inl (Ioo_subset_Icc_self (hi hy)))
  have he' : c.ξ y ∈ E := by
    change g (c.ξ y) ≠ 0
    rw [hw _ (Or.inl (hi hy)),(he y).mp (mem_singleton _)]
    exact one_ne_zero
  have ha : frontier Ω ∩ E ⊆ c.ξ '' Ioo 0 c.L := by
    intro x hx
    exact by_contra fun hn => hx.2 (hz x hx.1 hn)
  refine ⟨E,hg.continuous.isOpen_support,⟨_,hx,he'⟩,ha,?_⟩
  intro ψ hψ hw' a
  let w := fun z => a * ψ (c.ξ z) / (p.u z)^2
  have hd : ContDiffOn ℝ ∞ w U := by
    exact (contDiffOn_const.mul (hψ.comp c.smooth).contDiffOn).div
      (p.smooth_u.pow 2).contDiffOn (fun z hz => pow_ne_zero _ (p.in_pos z (hi hz)).ne')
  obtain ⟨q,hq,hc,hr,heq,hzero⟩ := smooth_restriction hk ho hv' hd
  refine ⟨q,h _ hq hc hr,⟨p.smooth_u.add hq,?_⟩,inlet_nonzero p (hr.trans hi),?_⟩
  · intro z h
    rw [Pi.add_apply,p.in_off z h,zero_add]
    exact image_eq_zero_of_notMem_tsupport fun hn => h (hi (hr hn))
  intro z hz
  by_cases ht : z ∈ closure V
  · rw [heq ht]
    exact mul_div_cancel₀ _ (pow_ne_zero _ (p.in_pos z hz).ne')
  have hn : c.ξ z ∉ E := by
    intro h
    have h' : z ∈ Function.support f := fun hf => h ((hw _ (Or.inl hz)).trans hf)
    exact ht (subset_closure (hs ▸ h'))
  have h₀ := hw' _ (c.frontier_mem dom (Or.inl (Ioo_subset_Icc_self hz))) hn
  rw [hzero z (by simp [w,h₀]),h₀,mul_zero,mul_zero]

end SingleControl.Signed
