module
public import SingleControl.HeightTopologyFailure
public import SingleControl.HeightTopologyAnalytic

/-! # The two-point height criterion -/

@[expose] public noncomputable section
namespace SingleControl.HeightTopology
open Set Filter TopologicalSpace Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}


open SingleControl.Wall
variable {x y t : ℝ} {φ : ℝ → ℝ}

def Isolated (p : Densities c) (φ : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ i : Fibre p t, weight p φ i.val ≠ 0 ∧
    ∀ j : Fibre p t, i ≠ j → weight p φ i.val ≠ weight p φ j.val

theorem isolated_pair (hx : p.u x = t) (hy : p.u y = t) (hne : x ≠ y)
    (h : ∀ z, p.u z = t → z = x ∨ z = y) :
    Isolated p φ t ↔ weight p φ x ≠ weight p φ y := by
  let i : Fibre p t := ⟨x,hx⟩
  let j : Fibre p t := ⟨y,hy⟩
  constructor
  · rintro ⟨k,_,hk⟩
    rcases h _ k.property with e|e
    · simpa only [e] using hk j (fun h => hne (e.symm.trans (congrArg Subtype.val h)))
    simpa only [e] using (hk i (fun h => hne.symm (e.symm.trans (congrArg Subtype.val h)))).symm
  intro hw
  by_cases hz : weight p φ x = 0
  · refine ⟨j,fun he => hw (hz.trans he.symm),fun k hk => ?_⟩
    have he := (h _ k.property).resolve_right fun e => hk (Subtype.ext e.symm)
    rw [he]
    exact hw.symm
  refine ⟨i,hz,fun k hk => ?_⟩
  have he := (h _ k.property).resolve_left fun e => hk (Subtype.ext e.symm)
  rw [he]
  exact hw

theorem opposite_slopes (ht : 0 < t) (hr : Regular p t) (hx : p.u x = t) (hy : p.u y = t)
    (hxy : x < y) (h : ∀ z, p.u z = t → z = x ∨ z = y) :
    0 < deriv p.u x ∧ deriv p.u y < 0 := by
  have hi := positive_preimage p ht hx
  have hj := positive_preimage p ht hy
  have hc := p.smooth_u.continuous
  have hd := p.smooth_u.continuous_deriv (by simp)
  constructor
  · apply lt_of_not_ge
    intro hn
    have hs := hd.continuousAt (gt_mem_nhds (lt_of_le_of_ne hn (hr x hx)))
    obtain ⟨l,r,ha,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hs (isOpen_Ioo.mem_nhds hi))
    obtain ⟨w,hw,hw'⟩ := exists_between ha.1
    have hw'' : w ∈ Ioo l r := ⟨hw,hw'.trans ha.2⟩
    have hw₀ : 0 < w := (hb hw'').2.1
    have htw : t < p.u w := hx ▸ (strictAntiOn_of_deriv_neg (convex_Ioo l r) hc.continuousOn
      (fun _ hz => (hb (interior_subset hz)).1) hw'' ha hw')
    have h₀ : p.u 0 < t := by rw [p.in_off _ (by simp)]; exact ht
    obtain ⟨z,hz,he⟩ := intermediate_value_Ioo hw₀.le hc.continuousOn ⟨h₀,htw⟩
    exact (h z he).elim (hz.2.trans hw').ne ((hz.2.trans hw').trans hxy).ne
  apply lt_of_not_ge
  intro hn
  have hs := hd.continuousAt (lt_mem_nhds (lt_of_le_of_ne hn (hr y hy).symm))
  obtain ⟨l,r,ha,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hs (isOpen_Ioo.mem_nhds hj))
  obtain ⟨w,hw,hw'⟩ := exists_between ha.2
  have hw'' : w ∈ Ioo l r := ⟨ha.1.trans hw,hw'⟩
  have hw₀ : w < c.L := (hb hw'').2.2
  have htw : t < p.u w := hy ▸ (strictMonoOn_of_deriv_pos (convex_Ioo l r) hc.continuousOn
    (fun _ hz => (hb (interior_subset hz)).1) ha hw'' hw)
  have h₀ : p.u c.L < t := by rw [p.in_off _ (by simp)]; exact ht
  obtain ⟨z,hz,he⟩ := intermediate_value_Ioo' hw₀.le hc.continuousOn ⟨h₀,htw⟩
  exact (h z he).elim (hxy.trans (hw.trans hz.1)).ne' (hw.trans hz.1).ne'

theorem noncancellation (ht : 0 < t) (hr : Regular p t) (hx : p.u x = t) (hy : p.u y = t)
    (hxy : x < y) (h : ∀ z, p.u z = t → z = x ∨ z = y) :
    Isolated p φ t ↔ φ x * |deriv p.u x|^2 + φ y * |deriv p.u y|^2 ≠ 0 := by
  obtain ⟨hx',hy'⟩ := opposite_slopes ht hr hx hy hxy h
  rw [isolated_pair hx hy hxy.ne h,weight,weight,abs_of_pos hx',abs_of_neg hy']
  apply not_congr
  constructor <;> intro he <;> linarith only [he]

end SingleControl.HeightTopology
