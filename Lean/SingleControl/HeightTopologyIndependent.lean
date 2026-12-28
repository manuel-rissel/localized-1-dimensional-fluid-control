module
public import SingleControl.HeightTopologyZeroEnergy

/-! # Independent boundary amplitudes work exactly for nonzero trace -/

@[expose] public noncomputable section
namespace SingleControl.HeightTopology
open Set Filter TopologicalSpace Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}


open LocalizedBoundary MeasureTheory Planar.InletProof
open scoped InnerProductSpace

variable {φ q α : ℝ → ℝ} {ν T t b ζ m : ℝ} {x : H Ω} {F : ℝ → H Ω} {y : X Ω}

def BoundedRatio (p : Densities c) (q : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ z ∈ region c, |q z / flux p z| ≤ C

theorem BoundedRatio.large (h : BoundedRatio p q) :
    ∃ C : ℝ, ∀ t > C, Inlet.Admissible p q t := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun t ht => .inl fun x hx => by linarith [(abs_le.mp (hC x hx)).1]⟩

theorem good_combination (dom : Domain Ω Γ) (hq : OnArcs c q) (hz : (∫ z, q z) = 0)
    (hb : BoundedRatio p q)
    (hm : StrictMonoOn (q / flux p) (Ioo 0 c.L) ∨ StrictAntiOn (q / flux p) (Ioo 0 c.L))
    (ht : Trace c φ) (hn : φ ≠ 0) :
    ∃ t : ℝ, Inlet.Admissible p q t ∧ combinedSteering p q φ t := by
  obtain ⟨C,hC⟩ := hb.large
  obtain ⟨s,hs⟩ := exists_gt C
  obtain ⟨t,hs'⟩ := exists_gt s
  have ha := hC s hs
  have ha' := hC t (hs.trans hs')
  by_contra h
  have hbad (x : ℝ) (hx : Inlet.Admissible p q x) : ¬ combinedSteering p q φ x :=
    fun hw => h ⟨x,hx,hw⟩
  have he := (fixed_combination_controls dom hq hz hm).1 φ ht hn
    (x := ⟨s,ha⟩) (y := ⟨t,ha'⟩) (hbad s ha) (hbad t ha')
  exact hs'.ne (congrArg Subtype.val he)

def Independent (p : Densities c) (q φ : ℝ → ℝ) : Prop :=
  ∀ ν T b ε ζ : ℝ, 0 < ν → 0 ≤ b → b < T → 0 < ε → 0 < ζ →
    ∀ x ∈ Solenoidal Ω, ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Ioo 0 T)) →
    ∀ k : ℕ, 1 ≤ k → ∀ L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k), ∀ v : X Ω,
    ∃ α β, Wall.Admissible T b ζ α ∧ Wall.Admissible T b ζ β ∧
      ∃ s : Trajectory p q φ ν T F α β, s.U 0 = x ∧
      ∃ y, s.U T = val Ω y ∧ ‖y-v‖ < ε ∧ L y = L v

theorem independent_of_combined (h : combinedSteering p q φ t) :
    Independent p q φ := by
  intro ν T b ε ζ hν hb hT hε hζ x hx F hf k hk L v
  have hd : 0 < |t| + 1 := by positivity
  obtain ⟨α,ha,y,⟨s,hs,hf'⟩,hy,hL⟩ := h.1 ν T b ε (ζ / (|t| + 1))
    hν hb hT hε (div_pos hζ hd) x hx F hf k hk L v
  refine ⟨_,α,?_,?_,s,hs,y,hf',hy,hL⟩
  · refine ⟨contDiff_const.mul ha.smooth,ha.compact.mul_left,
      (tsupport_mul_subset_right (f := fun _ => t) (g := α)).trans ha.support,?_,?_⟩
    · rw [intervalIntegral.integral_const_mul,ha.zero,mul_zero]
    intro a hat
    rw [intervalIntegral.integral_const_mul,abs_mul,mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)) ((lt_div_iff₀ hd).mp (ha.small a hat))
  refine ⟨ha.smooth,ha.compact,ha.support,ha.zero,?_⟩
  intro a hat
  exact (ha.small a hat).trans_le (div_le_self hζ.le (le_add_of_nonneg_left (abs_nonneg t)))

theorem Independent.controls (h : Independent p q φ) : Planar.ArcControl.Controls p q φ := by
  intro ν T hν hT x hx F hf k hk L v ε hε
  obtain ⟨α,β,ha,hb,s,hs,y,hy,he⟩ := h ν T 0 ε 1 hν le_rfl hT hε one_pos x hx F
    (hf.mono_measure (Measure.restrict_mono_set _ Ioo_subset_Icc_self)) k hk L v
  exact ⟨α,β,⟨ha.smooth,ha.compact,by rw [sub_self]; exact ha.support⟩,
    ⟨hb.smooth,hb.compact,by rw [sub_self]; exact hb.support⟩,s,hs,y,hy,he⟩

theorem Flow.rest (dom : Domain Ω Γ) (hq : OnArcs c q) (hz : (∫ z, q z) = 0)
    (hb : BoundedRatio p q) {β : ℝ → ℝ} (m : Flow p q ν T α β)
    (hν : 0 < ν) (hα : Control T T α) (hβ : Control T T β) (h₀ : m.U 0 = 0) :
    (∀ t ∈ Ioc 0 T, m.ω t = 0) ∧ (0 ≤ T → m.U T = 0) := by
  obtain ⟨C,hC⟩ := hb.large
  obtain ⟨t,ht⟩ := exists_gt C
  obtain ⟨k,r,hk,hr⟩ := (hC t ht).normalize hq hz
  obtain ⟨B,hB⟩ := m.potential dom hα.smooth.continuous hβ.smooth.continuous hk hr
  have he : m.U 0 = B 0 := h₀.trans (hB.off 0
    (image_eq_zero_of_notMem_tsupport fun h => by simpa using (hα.support h).1)
    (image_eq_zero_of_notMem_tsupport fun h => by simpa using (hβ.support h).1)).symm
  constructor
  · intro s hs
    obtain ⟨v,hv,hc⟩ := hB.jet hs
    rw [hB.vanish dom hν he (Ioc_subset_Icc_self hs),sub_self] at hv
    have hzero := val_injective dom.isOpen (hv.trans (map_zero _).symm)
    rw [← hc,hzero,map_zero]
  intro hT
  exact (hB.vanish dom hν he (right_mem_Icc.mpr hT)).trans (hB.off T
    (image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (hα.support h).2)
    (image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (hβ.support h).2))

theorem zero_trace (dom : Domain Ω Γ) (m : Wall.Motion p 0 ν T 0 α)
    (hν : 0 < ν) (hα : Control T T α) (h₀ : m.U 0 = 0) :
    (∀ t ∈ Ioc 0 T, m.vort t = 0) ∧ (0 ≤ T → m.U T = 0) := by
  let s : Flow p 0 ν T α 0 := ⟨m.U,m.u,m.vort,m.Dvort,m.continuous,m.energy,m.value,m.curl,
    m.curl_continuous,m.curl_energy,m.momentum,by
      intro t ht f hf hk
      simpa only [Pi.zero_apply,zero_mul,add_zero,Planar.Wall.q₀] using m.normal t ht f hf hk,by
      simpa only [Pi.zero_apply,mul_zero,zero_mul] using m.vorticity⟩
  exact s.rest dom ⟨contDiff_const,fun _ _ => rfl⟩ (by simp)
    ⟨0,fun _ _ => by simp⟩ hν hα ⟨contDiff_const,HasCompactSupport.zero,by simp⟩ h₀

theorem necessary (dom : Domain Ω Γ) (hq : OnArcs c q) (hz : (∫ z, q z) = 0)
    (hb : BoundedRatio p q) (h : Planar.ArcControl.Controls p q φ) : φ ≠ 0 := by
  intro he
  subst φ
  let v := Wall.KOne dom
  have hn : v ≠ 0 := fun h => Wall.KOne_ne_zero dom ((congrArg (val Ω) h).trans (map_zero _))
  obtain ⟨α,β,ha,hb',s,hs,y,hy,hd,_⟩ := h 1 1 one_pos one_pos 0 (Solenoidal Ω).zero_mem
    0 MemLp.zero 1 le_rfl 0 v ‖v‖ (norm_pos_iff.mpr hn)
  have hz' := (Flow.rest dom hq hz hb s one_pos ha hb' hs).2 zero_le_one
  have hy' := val_injective dom.isOpen ((hy.symm.trans hz').trans (map_zero _).symm)
  rw [hy',zero_sub,norm_neg] at hd
  exact lt_irrefl _ hd

theorem independent_iff (dom : Domain Ω Γ) (hq : OnArcs c q) (hz : (∫ z, q z) = 0)
    (hb : BoundedRatio p q)
    (hm : StrictMonoOn (q / flux p) (Ioo 0 c.L) ∨ StrictAntiOn (q / flux p) (Ioo 0 c.L))
    (ht : Trace c φ) : Independent p q φ ↔ φ ≠ 0 :=
  ⟨fun h => necessary dom hq hz hb h.controls, fun hn =>
    independent_of_combined (good_combination dom hq hz hb hm ht hn).choose_spec.2⟩

end SingleControl.HeightTopology
