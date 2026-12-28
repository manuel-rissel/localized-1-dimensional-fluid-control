module
public import SingleControl.SignedBoundary
import Boundary.SmoothCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signed rearrangements from a single locally available trace at a time

The weight in each potential remains the square of the inlet density.
The vorticity profile φ may change sign and may vanish on open intervals.
A smaller patch protects one point of its support against cancellation.
-/

@[expose] public noncomputable section
namespace SingleControl.GeneralTrace
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open SingleControl.Signed (Approximable Played Links through continuous_moves zero_field inlet_closed)
open scoped Topology ContDiff

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ} {φ : ℝ → ℝ}

/-- One patch works for every harmonic source and every real multiplier. -/
def Patch (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (φ : ℝ → ℝ) (E : Set Plane) :=
  frontier Ω ∩ E ⊆ c.ξ '' Ioo 0 c.L ∧
    ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ →
      (∀ x ∈ frontier Ω, x ∉ E → ψ x = 0) → ∀ a : ℝ,
      ∃ q : ℝ → ℝ, Available dom c Y φ q ∧ Inlet.Trace c (φ+q) ∧
        (∃ y, (φ+q) y ≠ 0) ∧ ∀ y ∈ Ioo 0 c.L, p.u y ^ 2 * q y = a * ψ (c.ξ y)

/-- Shrink the available interval away from one point where the profile
is nonzero. Every added trace then leaves the value at that point fixed. -/
theorem patch (p : Densities c) (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (hl : LocalTraces dom c Y φ) :
    ∃ E : Set Plane, IsOpen E ∧ (frontier Ω ∩ E).Nonempty ∧ Patch dom p Y φ E := by
  obtain ⟨D, hd, ⟨u, hu⟩, hiD, hav⟩ := hl
  obtain ⟨z, hz⟩ := hne
  let U := D ∩ ({z} : Set ℝ)ᶜ
  have ho : IsOpen U := hd.inter isClosed_singleton.isOpen_compl
  have hi : U ⊆ Ioo 0 c.L := inter_subset_left.trans hiD
  obtain ⟨y, hy⟩ : U.Nonempty := by
    by_cases h : u = z
    · subst z
      have hm : D ∈ 𝓝[>] u := mem_nhdsWithin_of_mem_nhds (hd.mem_nhds hu)
      obtain ⟨y, hy, hy'⟩ := ((eventually_mem_set.mpr hm).and eventually_mem_nhdsWithin).exists
      exact ⟨y, hy, (show u < y from hy').ne'⟩
    exact ⟨u, hu, h⟩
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
  have hprotect : (φ+q) z ≠ 0 := by
    have hqz : z ∉ tsupport q := fun h => (hr h).2 rfl
    rwa [Pi.add_apply, image_eq_zero_of_notMem_tsupport hqz, add_zero]
  refine ⟨q, hav _ hq hc (hr.trans inter_subset_left), ⟨hφ.smooth.add hq, ?_⟩, ⟨z,hprotect⟩, ?_⟩
  · intro z h
    rw [Pi.add_apply,hφ.off z h,zero_add]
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

theorem harmonic_field (dom : Domain Ω Γ)
    {g f : Switched.Stream} {q : ℝ → ℝ} (hg : Weighted p (φ+q) g)
    (hf : Weighted p φ f) (hs : s.Harmonic Ω)
    (hw : ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo 0 c.L → s.ψ x = 0)
    (he : ∀ y ∈ Ioo 0 c.L, p.u y ^ 2 * q y = a * s.ψ (c.ξ y))
    (B : Extension.Flow (closure Ω) (-g.ψ)) (x) (hx : x ∈ closure Ω) :
    -B.Z x = Extension.field f.ψ x + a • Extension.field s.ψ x := by
  let w := (g.ψ - f.ψ) - a • s.ψ
  have h₁ : ContDiff ℝ ∞ (g.ψ-f.ψ) := g.smooth.sub f.smooth
  have h₂ : ContDiff ℝ ∞ (a • s.ψ) := s.smooth.const_smul a
  have hb : ∀ z ∈ frontier Ω, w z = 0 := by
    intro z hz
    by_cases hi : z ∈ c.ξ '' Ioo 0 c.L
    · obtain ⟨y,hy,rfl⟩ := hi
      simp only [w,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hg.2.1 _ hy,hf.2.1 _ hy,
        Pi.add_apply,← he y hy]
      ring
    simp [w,hg.2.2 _ hz hi,hf.2.2 _ hz hi,hw z hz hi]
  have hl (z) (hz : z ∈ Ω) : planarLap w z = 0 := by
    unfold w
    rw [lap_difference h₁ h₂,lap_difference g.smooth f.smooth,lap_scale a s.smooth,
      planarLap,planarLap,planarLap,hg.1 z hz,hf.1 z hz,hs z hz]
    simp
  have hz := zero_field (ψ := w) dom (h₁.sub h₂) hb hl hx
  have hsub := ((g.smooth.differentiable (by simp) x).hasFDerivAt.sub
    (f.smooth.differentiable (by simp) x).hasFDerivAt).fderiv
  have hd := ((h₁.differentiable (by simp) x).hasFDerivAt.sub
    (h₂.differentiable (by simp) x).hasFDerivAt).fderiv
  have hs' := fderiv_const_smul (s.smooth.differentiable (by simp) x) a
  rw [B.agree x hx]
  have hx₁ := congrArg Prod.fst hz
  have hx₂ := congrArg Prod.snd hz
  simp only [w,Extension.field,hd,hsub,hs',smul_apply,sub_apply,smul_eq_mul,
    Pi.zero_apply,Prod.fst_zero,Prod.snd_zero] at hx₁ hx₂
  ext <;> simp [Extension.field,fderiv_neg] <;> linarith only [hx₁,hx₂]

/-- At time r>0 add a trace of size t/r to produce signed displacement t.
The generator from φ contributes an error bounded by r times a fixed constant. -/
theorem approximable (hw : WeightedControl dom p Y φ) (hφ : Inlet.Trace c φ)
    (hne : ∃ z, φ z ≠ 0) (hl : LocalTraces dom c Y φ) (hp : Patch dom p Y φ E)
    {Z : Plane → Plane} (hg : Z ∈ SingleControl.Chart.sources Ω E) (t : ℝ) :
    Approximable dom c Y φ Z t := by
  obtain ⟨U, _, _, _, h⟩ := hl
  have ha := h 0 contDiff_const (by simp [HasCompactSupport]) (by simp)
  obtain ⟨f, hf, _⟩ := hw 0 ha (by simpa using hφ) (by simpa using hne)
  rw [add_zero] at hf
  obtain ⟨M, hM⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (Extension.field_smooth f.smooth).continuous.continuousOn
  obtain ⟨s, hs, hb, hz⟩ := hg
  refine ⟨M, ?_⟩
  intro r hr
  obtain ⟨q, hq, htr, hn, he⟩ := hp.2 s.ψ s.smooth hb (t/r)
  obtain ⟨g, hweight, B, hB, hplay⟩ := hw q hq htr hn
  refine ⟨_, B, hB, hplay r hr, ?_⟩
  intro x hx
  have hfield := harmonic_field dom hweight hf hs
    (fun y hy h => hb y hy (fun h' => h (hp.1 ⟨hy,h'⟩))) he B x hx
  rw [neg_smul, ← smul_neg, hfield, hz hx, smul_add, smul_smul, mul_div_cancel₀ _ hr.ne',
    add_sub_cancel_right, norm_smul_of_nonneg hr.le]
  exact mul_le_mul_of_nonneg_left (hM x hx) hr.le

/-- Concatenate the individual signed motions before a cut.
No joint availability of their traces is needed. -/
theorem word (hd : Disjoint (inlet c)ᶜ (frontier Ω ∩ E))
    (hA : ∀ Z ∈ SingleControl.Chart.sources Ω E, ∀ t, Approximable dom c Y φ Z t)
    (hc : IsCompact C) (hi : C ⊆ closure Ω) {w : Plane → Plane}
    (h : Moves (SingleControl.Chart.sources Ω E) (inlet c)ᶜ C w)
    (l : Cut.Passage Ω) (hm : MapsTo l.back l.active C) :
    Links dom c Y φ l (through dom hd l hm h) := by
  induction h generalizing l with
  | stay => exact Links.refl _ _ _ _ _
  | flow g hg t hs =>
    let δ (n : ℕ) := 1/((n:ℝ)+1)
    have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    choose v hv ha he using fun n => (hA _ hg t).approximate g hg hd hc hi hs l hm
      (show 0 < δ n by unfold δ; positivity)
    apply Links.limit (v := through dom hd l hm (.flow g hg t hs)) hv ha
    intro x hx
    exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (he n x hx).le) hδ)
  | comp hf hg first last =>
    let u := through dom hd l hm hf
    have hv := SingleControl.Chart.preserve dom (inlet_closed c).isOpen_compl hd hf hi
    have h₁ := first hc hi l hm
    have h₂ := last (hc.image (continuous_moves hf)) (image_subset_iff.mpr hv)
      u (fun _ hx => mem_image_of_mem _ (hm hx))
    exact h₁.comp h₂

/-- For any nonzero signed inlet profile the availability of one trace at
a time on an open inlet patch suffices for the elementary rearrangements. -/
theorem elementary (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (hl : LocalTraces dom c Y φ) : Elementary dom c Y φ := by
  obtain ⟨E, ho, he, hp⟩ := patch p hφ hne hl
  have hd : Disjoint (inlet c)ᶜ (frontier Ω ∩ E) :=
    disjoint_compl_left.mono_right (hp.1.trans (image_mono Ioo_subset_Icc_self))
  have hw := weighted_control dom hY hφ hne
  obtain ⟨m, hcut, hs⟩ := Cut.clearing_cut dom hY
  have hwords : Words dom m φ E (inlet c)ᶜ (inlet_closed c).isOpen_compl hd := by
    intro L hL v hv
    let l := Cut.last m.flow dom.isOpen L hL.le
    have hc := Cut.compact m.flow dom.bounded hL.le
    have hi := Cut.initial_sub m.flow (Ω := closure Ω) hL.le
    have hm : MapsTo l.back l.active (Cut.initial m.flow (closure Ω) L) :=
      fun _ hx => (Cut.accepted m.flow hL.le hx).1
    exact word hd (fun _ hg t => approximable hw hφ hne hl hp hg t) hc hi hv l hm
  exact hwords.clear ho he hs hcut hY hφ hne

/-- In particular, every finite linear observation can be matched exactly
for fixed data. The input is LocalTraces, the single-trace availability
condition for the variational evolution at viscosity one. -/
theorem controls (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (hl : LocalTraces dom c Y φ) : Wall.Controls p φ :=
  (hl.testControl (elementary hY hφ hne hl) hY hφ hne).controls

end SingleControl.GeneralTrace
