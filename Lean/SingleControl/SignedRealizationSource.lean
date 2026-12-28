module
public import SingleControl.GeneralTrace
public import SingleControl.SignedPermitted
public import SingleControl.SignedForward
public import SingleControl.ReflectionPackets

/-! # Physical probe flows for a signed wall profile -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open SingleControl.Signed (Approximable Played Links through continuous_moves zero_field inlet_closed
  disjoint move_sub scalar Positive positive_source positive_weighted field_neg extend_clear)
open scoped Topology ContDiff

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ} {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}

/-- Standing assumptions on the signed profile. -/
structure Law (p : Densities c) where
  φ : ℝ → ℝ
  trace : Inlet.Trace c φ
  nonzero : ∃ z, φ z ≠ 0

variable {I : Law p}

variable {q : ℝ → ℝ} {Z : Plane → Plane} {w : Plane → Plane}

theorem weighted_baseline (hw : WeightedControl dom p Y I.φ) (hq : Available dom c Y I.φ q) :
    ∃ f : Switched.Stream, Weighted p I.φ f ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ closure Ω, ‖Extension.field f.ψ x‖ ≤ M := by
  have ha := scalar hq 0
  rw [zero_smul] at ha
  obtain ⟨f,hf,_⟩ := hw 0 ha (by simpa using I.trace) (by simpa using I.nonzero)
  obtain ⟨M,hM⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (Extension.field_smooth f.smooth).continuous.continuousOn
  exact ⟨f,by simpa using hf,max M 0,le_max_right _ _,fun x hx =>
    (hM x hx).trans (le_max_left _ _)⟩

/-- An arbitrary single available trace, with no assumption of a common
patch or of support strictly away from the endpoints. -/
def probes (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (I : Law p) : Fields :=
  {Z | ∃ q, Available dom c Y I.φ q ∧ Inlet.Trace c q ∧
    ∃ s : Switched.Stream, Weighted p q s ∧ EqOn Z (Extension.field s.ψ) (closure Ω)}

theorem probes_sub : probes dom p Y I ⊆ SingleControl.Chart.sources Ω (inlet c) := by
  rintro Z ⟨q,_,_,s,hs,hZ⟩
  refine ⟨s,hs.1,?_,hZ⟩
  intro x hx hn
  exact hs.2.2 x hx fun h => hn (image_mono Ioo_subset_Icc_self h)

/-- Avoid complete cancellation of the background without excluding a
trace proportional to it. The bounded correction costs order r in time r. -/
theorem adjust (I : Law p) (q : ℝ → ℝ) (a : ℝ) :
    ∃ b : ℝ, ‖b‖ ≤ 1 ∧ ∃ y, (I.φ+(a+b) • q) y ≠ 0 := by
  obtain ⟨y,hy⟩ := I.nonzero
  by_cases he : I.φ y + a * q y = 0
  · refine ⟨1,by simp,y,?_⟩
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,one_mul,← add_assoc,he,zero_add]
    intro hz
    exact hy (by simpa [hz] using he)
  exact ⟨0,by simp,y,by simpa using he⟩

theorem approximable_probe (hY : ProfileLift p Y) (hZ : Z ∈ probes dom p Y I) (t : ℝ) :
    Approximable dom c Y I.φ Z t := by
  obtain ⟨q,hq,htr,s,hs,hz⟩ := hZ
  have hw := weighted_control dom hY (I.trace) (I.nonzero)
  obtain ⟨f,hf,M,_,hm⟩ := weighted_baseline hw hq
  obtain ⟨N,hN⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (Extension.field_smooth s.smooth).continuous.continuousOn
  refine ⟨M+N,?_⟩
  intro r hr
  obtain ⟨b,hb,hne⟩ := adjust I q (t/r)
  have htr' : Inlet.Trace c (I.φ+(t/r+b) • q) := by
    refine ⟨I.trace.smooth.add (htr.smooth.const_smul (t/r+b)),?_⟩
    intro y hy
    rw [Pi.add_apply,I.trace.off _ hy,Pi.smul_apply,htr.off _ hy,smul_zero,add_zero]
  obtain ⟨g,hg,B,hB,hplay⟩ := hw _ (scalar hq _) htr' hne
  refine ⟨_,B,hB,hplay r hr,?_⟩
  intro x hx
  have he (y) (hy : y ∈ Ioo 0 c.L) :
      p.u y ^ 2 * ((t/r+b) • q) y = (t/r+b) * s.ψ (c.ξ y) := by
    rw [hs.2.1 y hy,Pi.smul_apply,smul_eq_mul]
    ring
  have h := GeneralTrace.harmonic_field dom hg hf hs.1 hs.2.2 he B x hx
  rw [neg_smul,← smul_neg,h,hz hx,add_smul,add_comm ((t/r) • _) (b • _),← add_assoc,
    smul_add,smul_smul,mul_div_cancel₀ _ hr.ne',add_sub_cancel_right,norm_smul_of_nonneg hr.le]
  apply mul_le_mul_of_nonneg_left _ hr.le
  refine (norm_add_le _ _).trans (add_le_add (hm _ hx) ?_)
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (hN _ hx)

theorem single_probe (hY : ProfileLift p Y) (g : Extension.Flow K ψ)
    (hg : g.Z ∈ probes dom p Y I)
    (hc : IsCompact C) (hi : C ⊆ closure Ω)
    (hs : ∀ x ∈ C, ∀ b, |b| ≤ |t| → g.Φ b x ∉ inlet c)
    (l : Cut.Passage Ω) (hm : MapsTo l.back l.active C) :
    Links dom c Y I.φ l (through dom (disjoint_compl_left.mono_right inter_subset_right)
      l hm (.flow g (probes_sub hg) t hs)) := by
  let δ (n : ℕ) := 1/((n:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := approximable_probe hY hg t
  let hd : Disjoint (inlet c)ᶜ (frontier Ω ∩ inlet c) :=
    disjoint_compl_left.mono_right inter_subset_right
  choose v hv ha he using fun n => h.approximate g (probes_sub hg) hd hc hi hs l hm
    (show 0 < δ n by unfold δ; positivity)
  apply Links.limit (v := through dom hd l hm (.flow g (probes_sub hg) t hs)) hv ha
  intro x hx
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (he n x hx).le) hδ)

theorem probe_word (hY : ProfileLift p Y) (hc : IsCompact C) (hi : C ⊆ closure Ω)
    (h : Moves (probes dom p Y I) (inlet c)ᶜ C w)
    (l : Cut.Passage Ω) (hm : MapsTo l.back l.active C) :
    Links dom c Y I.φ l (through dom (disjoint c) l hm (move_sub h probes_sub)) := by
  induction h generalizing l with
  | stay => exact Links.refl _ _ _ _ _
  | flow g hg t hs => exact single_probe hY g hg hc hi hs l hm
  | comp hf hg first last =>
    let u := through dom (disjoint c) l hm (move_sub hf probes_sub)
    have hv := SingleControl.Chart.preserve dom (inlet_closed c).isOpen_compl
      (disjoint c) (move_sub hf probes_sub) hi
    have h₁ := first hc hi l hm
    have h₂ := last (hc.image (continuous_moves hf)) (image_subset_iff.mpr hv)
      u (fun _ hx => mem_image_of_mem _ (hm hx))
    exact h₁.comp h₂

/-- Each intermediate probe only needs its own available trace. -/

theorem probe_limit (hY : ProfileLift p Y) (hc : IsCompact C) (hi : C ⊆ closure Ω)
    (hm : MapsTo l.back l.active C) (ha : v.active = l.active)
    (hb : EqOn v.back (w ∘ l.back) l.active)
    (hw : ∀ ε : ℝ, 0 < ε → ∃ b, Moves (probes dom p Y I) (inlet c)ᶜ C b ∧
      ∀ x ∈ C, dist (b x) (w x) < ε) :
    Links dom c Y I.φ l v := by
  let δ (n : ℕ) := 1/((n:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose b hmove he using fun n => hw (δ n) (by unfold δ; positivity)
  apply Links.limit (fun n => probe_word hY hc hi (hmove n) l hm) (fun _ => ha.symm)
  intro x hx
  rw [ha] at hx
  rw [hb hx]
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (he n _ (hm hx)).le) hδ)

end SingleControl.SignedRealization
