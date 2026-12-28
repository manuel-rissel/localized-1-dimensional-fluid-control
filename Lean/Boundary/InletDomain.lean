module
public import Boundary.Potential

/-!
# Entrance coordinates across the open inlet

The first passage through the fluid extends backwards as far as the
trajectory stays outside the closed fluid domain. The extended strip
need only be open near time zero. Taking its interior leaves every
positive first passage and every open inlet label intact.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Filter Spatial
open scoped Topology

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}

namespace PotentialData

/-- Strict transversality also controls the exterior half of a flow box. -/
theorem exterior (d : PotentialData c) (f : Extension.Flow (closure Ω) d.stream)
    (y : ℝ) (hy : y ∈ Ioo (1:ℝ) 2) :
    ∀ᶠ u : Plane in 𝓝 (0,y), u.1 < 0 → Transit.entrance f.Φ c.ξ u ∉ closure Ω := by
  obtain ⟨ρ,hρ,_,_,hs,hn⟩ := c.normal y (inlet_sub hy)
  have hwall := chart_zero_near (inlet_sub hy) hρ.continuous hs
  have hneg := (GatePair.inlet_flux y hy).2.2
  rw [← d.defining_flux f (inlet_sub hy) hn] at hneg
  have hin := neg_of_mul_neg_right (neg_of_mul_neg_right hneg (c.rate_pos y).le)
    (inv_nonneg.mpr (norm_nonneg _))
  let E := Transit.entrance f.Φ c.ξ
  let g : Plane → ℝ := fun u => fderiv ℝ ρ (E u) (f.Z (E u))
  have hE : ContinuousAt E (0,y) := (d.regular f _ hy).continuousAt
  have he : E (0,y) = c.ξ y := f.identity _
  have hc : ContinuousAt g (0,y) :=
    ((hρ.continuous_fderiv (by simp)).continuousAt.comp hE).clm_apply
      (f.smooth.continuous.continuousAt.comp hE)
  have hg : g (0,y) < 0 := by simpa [g, he] using hin
  have hu : ∀ᶠ u : Plane in 𝓝 (0,y), ∀ r ∈ Icc (0:ℝ) 1, g (r*u.1, u.2) < 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r _
    have hcont : ContinuousAt (fun p : Plane × ℝ => (p.2 * p.1.1, p.1.2)) ((0,y), r) :=
      ((continuous_snd.mul continuous_fst.fst).prodMk continuous_fst.snd).continuousAt
    have hlim : Tendsto (fun p : Plane × ℝ => (p.2 * p.1.1, p.1.2))
        (𝓝 ((0,y),r)) (𝓝 (0,y)) := by
      simpa [ContinuousAt] using hcont
    exact hlim.eventually (hc.eventually (gt_mem_nhds hg))
  rw [← he] at hs
  filter_upwards [hu,continuous_snd.continuousAt.eventually hwall,
    hE.eventually hs.eventually_nhds] with u hu' hw hs' hp hcl
  have hder (t : ℝ) :
      HasDerivAt (fun s => ρ (f.Φ s (c.ξ u.2))) (g (t,u.2)) t :=
    (hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (f.curve _ _)
  obtain ⟨t, ht, hsl⟩ := exists_hasDerivAt_eq_slope _ _ hp
    (fun t _ => (hder t).continuousAt.continuousWithinAt) (fun t _ => hder t)
  have hlt := hu' (t/u.1)
    ⟨div_nonneg_of_nonpos ht.2.le hp.le, (div_le_one_of_neg hp).mpr ht.1.le⟩
  rw [div_mul_cancel₀ _ hp.ne, hsl, f.identity, hw, zero_sub, zero_sub] at hlt
  have hlt' := (div_lt_iff₀ (neg_pos.mpr hp)).mp hlt
  rw [zero_mul, neg_lt_zero] at hlt'
  have hpos : 0 < ρ (E u) := hlt'
  obtain ⟨_,hm,he',hp'⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually
    (hs'.and (hρ.continuous.continuousAt.eventually (lt_mem_nhds hpos)))).exists
  exact hp'.not_ge (he'.mp hm).le

end PotentialData

namespace SteadyFlow

variable (v : SteadyFlow c)

/-- Both sides of a section through the inlet, stopped at the first contact. -/
def inletStrip : Set Plane :=
  {r | r.2 ∈ Ioo (1:ℝ) 2 ∧
    (∀ s ∈ Ioc 0 r.1, v.Φ s (c.ξ r.2) ∈ Ω) ∧
    ∀ s ∈ Ico r.1 0, v.Φ s (c.ξ r.2) ∉ closure Ω}

theorem region_subset_inletStrip : v.region ⊆ v.inletStrip := by
  intro r hr
  exact ⟨hr.2.1,hr.2.2,fun _ hs => False.elim (hs.2.not_ge (hr.1.le.trans hs.1))⟩

theorem inletStrip_label {y : ℝ} (hy : y ∈ Ioo (1:ℝ) 2)
    (he : ∀ᶠ u : Plane in 𝓝 (0,y), u.1 < 0 → Transit.entrance v.Φ c.ξ u ∉ closure Ω) :
    (0,y) ∈ interior v.inletStrip := by
  have hstay : ∀ᶠ u : Plane in 𝓝 (0,y), ∀ r ∈ Icc (0:ℝ) 1,
      (0 < r*u.1 → v.Φ (r*u.1) (c.ξ u.2) ∈ Ω) ∧
      (r*u.1 < 0 → v.Φ (r*u.1) (c.ξ u.2) ∉ closure Ω) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r _
    have hcont : ContinuousAt (fun p : Plane × ℝ => (p.2 * p.1.1, p.1.2)) ((0,y), r) :=
      ((continuous_snd.mul continuous_fst.fst).prodMk continuous_fst.snd).continuousAt
    have hlim : Tendsto (fun p : Plane × ℝ => (p.2 * p.1.1, p.1.2))
        (𝓝 ((0,y),r)) (𝓝 (0,y)) := by
      simpa [ContinuousAt] using hcont
    exact hlim.eventually ((v.inward y hy).and he)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hstay,continuous_snd.continuousAt.eventually (isOpen_Ioo.eventually_mem hy)]
    with u hu hy'
  refine ⟨hy',?_,?_⟩
  · intro t ht
    have hp := ht.1.trans_le ht.2
    have h := (hu (t/u.1) ⟨div_nonneg ht.1.le hp.le, (div_le_one hp).mpr ht.2⟩).1
    rw [div_mul_cancel₀ _ hp.ne'] at h
    exact h ht.1
  · intro t ht
    have hp := ht.1.trans_lt ht.2
    have h := (hu (t/u.1)
      ⟨div_nonneg_of_nonpos ht.2.le hp.le, (div_le_one_of_neg hp).mpr ht.1⟩).2
    rw [div_mul_cancel₀ _ hp.ne] at h
    exact h ht.2

theorem inletStrip_wall (hΩ : IsOpen Ω) {r : Plane} (hr : r ∈ v.inletStrip)
    (hf : Transit.entrance v.Φ c.ξ r ∈ frontier Ω) : r.1 = 0 := by
  rcases lt_trichotomy r.1 0 with h | h | h
  · exact False.elim (hr.2.2 _ ⟨le_rfl,h⟩ hf.1)
  · exact h
  · apply False.elim
    apply hf.2
    rw [hΩ.interior_eq]
    exact hr.2.1 _ ⟨h,le_rfl⟩

/-- Two distinct passages through the same point would force a second
contact with the wall before the end of one of the passages. -/
theorem inletStrip_injective (hΩ : IsOpen Ω) :
    InjOn (Transit.entrance v.Φ c.ξ) v.inletStrip := by
  have hinj (s : ℝ) : Function.Injective (v.Φ s) := by
    intro z w e
    simpa only [← v.group, neg_add_cancel, v.identity] using congrArg (v.Φ (-s)) e
  have hshort (u : Plane) (hu : u ∈ v.inletStrip)
      (w : Plane) (hw : w ∈ v.inletStrip)
      (e : Transit.entrance v.Φ c.ξ u = Transit.entrance v.Φ c.ξ w) :
      w.1 ≤ u.1 := by
    by_contra! h
    have hz := PotentialData.on_wall (c := c) (PotentialData.inlet_sub hu.1)
    have hx := PotentialData.on_wall (c := c) (PotentialData.inlet_sub hw.1)
    rcases le_or_gt 0 u.1 with hp | hp
    · have e' : c.ξ u.2 = v.Φ (w.1 - u.1) (c.ξ w.2) := by
        apply hinj u.1
        rw [← v.group, add_sub_cancel]
        exact e
      apply hz.2
      rw [hΩ.interior_eq, e']
      exact hw.2.1 _ ⟨sub_pos.mpr h, sub_le_self _ hp⟩
    rcases le_or_gt w.1 0 with hn | hn
    · have e' : c.ξ w.2 = v.Φ (u.1 - w.1) (c.ξ u.2) := by
        apply hinj w.1
        rw [← v.group, add_sub_cancel]
        exact e.symm
      have hcl := hx.1
      rw [e'] at hcl
      exact hu.2.2 _ ⟨by linarith, sub_neg.mpr h⟩ hcl
    · apply hu.2.2 _ ⟨le_rfl,hp⟩
      rw [show v.Φ u.1 (c.ξ u.2) = v.Φ w.1 (c.ξ w.2) from e]
      exact subset_closure (hw.2.1 _ ⟨hn,le_rfl⟩)
  intro u hu w hw e
  have he := le_antisymm (hshort w hw u hu e.symm) (hshort u hu w hw e)
  unfold Transit.entrance at e
  rw [he] at e
  exact Prod.ext he (c.inj (PotentialData.inlet_sub hu.1) (PotentialData.inlet_sub hw.1)
    (hinj _ e))

end SteadyFlow

/-- The first-passage map is one-to-one on an open set containing the
whole passage strip together with its open inlet. The only preimages of
wall points in that set are the inlet labels at time zero. -/
theorem PotentialData.inlet_domain (d : PotentialData c) :
    ∃ U : Set Plane, IsOpen U ∧ d.steady.region ⊆ U ∧
      (∀ y ∈ Ioo (1:ℝ) 2, (0,y) ∈ U) ∧
      (∀ r ∈ U, r.2 ∈ Ioo (1:ℝ) 2) ∧
      InjOn (Transit.entrance d.steady.Φ c.ξ) U ∧
      (∀ r ∈ U, Transit.entrance d.steady.Φ c.ξ r ∈ frontier Ω → r.1 = 0) := by
  have ho := Transit.isOpen_strip d.dom.isOpen isOpen_Ioo d.steady.regular d.steady.inward
  let f := Classical.choice (Extension.exists_extension d.dom.bounded.closure d.stream d.smooth)
  exact ⟨interior d.steady.inletStrip, isOpen_interior,
    interior_maximal d.steady.region_subset_inletStrip ho,
    fun y hy => d.steady.inletStrip_label hy (d.exterior f y hy),
    fun _ hr => (show _ ∈ d.steady.inletStrip from interior_subset hr).1,
    (d.steady.inletStrip_injective d.dom.isOpen).mono interior_subset,
    fun _ hr => d.steady.inletStrip_wall d.dom.isOpen (interior_subset hr)⟩

end LocalizedBoundary
