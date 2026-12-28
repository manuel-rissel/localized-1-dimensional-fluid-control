module
public import Boundary.Spatial
public import PDE.Analysis.MeasureTheory.LpNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Space-time and iterated square integrability of the applied force -/

@[expose] public noncomputable section
namespace SingleControl.ForceFubini

open Set Filter MeasureTheory LocalizedBoundary.Spatial TopologicalSpace
open scoped ENNReal Topology

variable {Ω : Set Plane} {T : ℝ}

/-- Time and space carry the measures used by the weak formulation. -/
abbrev time (T : ℝ) : Measure ℝ := volume.restrict (Ioo 0 T)
abbrev space (Ω : Set Plane) : Measure Plane := volume.restrict Ω
abbrev product (Ω : Set Plane) (T : ℝ) := (time T).prod (space Ω)
abbrev Joint (Ω : Set Plane) (T : ℝ) := Lp Vec 2 (product Ω T)
abbrev Iterated (Ω : Set Plane) (T : ℝ) := Lp (H Ω) 2 (time T)

theorem product_eq_restrict (Ω : Set Plane) (T : ℝ) :
    product Ω T = volume.restrict (Ioo 0 T ×ˢ Ω) := by
  rw [Measure.volume_eq_prod ℝ Plane]
  exact Measure.prod_restrict _ _

/-- The spatial class coincides with the indicated section for almost every time. -/
def Represents (F : ℝ × Plane → Vec) (g : ℝ → H Ω) (T : ℝ) : Prop :=
  ∀ᵐ t ∂time T, ⇑(g t) =ᵐ[space Ω] fun x => F (t, x)

private theorem measurable_of_sq_dist {g : ℝ → H Ω}
    (h : ∀ q : H Ω, Measurable fun t => ‖g t - q‖ ^ 2) : StronglyMeasurable g := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let : MeasurableSpace (H Ω) := borel _
  let : BorelSpace (H Ω) := ⟨rfl⟩
  have hb : IsTopologicalBasis {u : Set (H Ω) | ∃ q r, u = Metric.ball q r} := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨q, r, rfl⟩
      exact Metric.isOpen_ball
    · intro q u hq hu
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hu q hq
      exact ⟨_, ⟨q, r, rfl⟩, Metric.mem_ball_self hr, hsub⟩
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro u hu
  obtain ⟨s, hs, hc, rfl⟩ := hb.exists_countable_biUnion_of_isOpen hu
  simp only [preimage_iUnion]
  apply MeasurableSet.biUnion hc
  intro b hbs
  obtain ⟨q, r, rfl⟩ := hs hbs
  have hd : Measurable (fun t => dist (g t) q) := by
    simpa only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)] using (h q).sqrt
  exact measurableSet_lt hd measurable_const

private theorem section_sq {F : ℝ × Plane → Vec} {t : ℝ} {q : H Ω}
    (h : ⇑q =ᵐ[space Ω] fun x => F (t, x)) :
    ‖q‖ ^ 2 = ∫ x, ‖F (t, x)‖ ^ 2 ∂space Ω := by
  rw [Lp.norm_sq_eq_integral_norm_sq]
  exact integral_congr_ae (h.fun_comp fun v => ‖v‖ ^ 2)

/-- Fubini gives integrable sections almost everywhere. Distances to spatial
classes are measurable by integration, so these sections give a Bochner force. -/
theorem exists_iterated (F : Joint Ω T) :
    ∃ g : Iterated Ω T, Represents F g T := by
  classical
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  have hsec : ∀ᵐ t ∂time T, MemLp (fun x => F (t,x)) 2 (space Ω) := by
    filter_upwards [hi.prod_right_ae] with t ht
    exact (memLp_two_iff_integrable_sq_norm
      ((Lp.stronglyMeasurable F).comp_measurable measurable_prodMk_left).aestronglyMeasurable).mpr ht
  obtain ⟨s, hs, hsm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hsec)
  have good (t : ℝ) (ht : t ∉ s) : MemLp (fun x => F (t,x)) 2 (space Ω) :=
    by_contra fun h => ht (hs h)
  let g (t : ℝ) : H Ω := if ht : t ∈ s then 0 else (good t ht).toLp _
  have hg (t : ℝ) (ht : t ∉ s) : ⇑(g t) =ᵐ[space Ω] fun x => F (t,x) := by
    simp only [g, dite_eq_right ht]
    exact (good t ht).coeFn_toLp
  have hmeas : StronglyMeasurable g := by
    apply measurable_of_sq_dist
    intro q
    let k (p : ℝ × Plane) := ‖F p - q p.2‖ ^ 2
    have hk : StronglyMeasurable k :=
      (((Lp.stronglyMeasurable F).sub ((Lp.stronglyMeasurable q).comp_measurable
        measurable_snd)).norm.measurable.pow_const 2).stronglyMeasurable
    have he : (fun t => ‖g t - q‖ ^ 2) =
        s.piecewise (fun _ => ‖(0 : H Ω) - q‖ ^ 2) (fun t => ∫ x, k (t,x) ∂space Ω) := by
      funext t
      by_cases ht : t ∈ s
      · simp [g, ht]
      rw [piecewise_eq_of_notMem _ _ _ ht, Lp.norm_sq_eq_integral_norm_sq]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (g t) q, hg t ht] with x hx hx'
      simp only [hx, Pi.sub_apply, hx', k]
    rw [he]
    exact Measurable.piecewise hsm measurable_const hk.integral_prod_right'.measurable
  have ha : ∀ᵐ t ∂time T, t ∉ s := ae_iff.mpr (by simpa using hz)
  have hmem : MemLp g 2 (time T) := by
    apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr
    apply hi.integral_prod_left.congr
    filter_upwards [ha] with t ht
    exact (section_sq (F := F) (t := t) (hg t ht)).symm
  refine ⟨hmem.toLp g, ?_⟩
  unfold Represents
  filter_upwards [ha, hmem.coeFn_toLp] with t ht hgt
  rw [hgt]
  exact hg t ht


theorem Represents.norm_eq {F : Joint Ω T} {g : Iterated Ω T}
    (h : Represents F g T) : ‖g‖ = ‖F‖ := by
  apply (sq_eq_sq₀ (norm_nonneg g) (norm_nonneg F)).mp
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  rw [Lp.norm_sq_eq_integral_norm_sq g, Lp.norm_sq_eq_integral_norm_sq F, integral_prod _ hi]
  apply integral_congr_ae
  unfold Represents at h
  filter_upwards [h] with t ht
  exact section_sq (F := F) (t := t) ht

theorem Represents.unique {F : ℝ × Plane → Vec} {g k : Iterated Ω T}
    (hg : Represents F g T) (hk : Represents F k T) : g = k := by
  apply Lp.ext
  unfold Represents at hg hk
  filter_upwards [hg, hk] with t ht ht'
  exact Lp.ext (ht.trans ht'.symm)

theorem Represents.add {F G : Joint Ω T} {g k : Iterated Ω T}
    (hg : Represents F g T) (hk : Represents G k T) :
    Represents (F + G : Joint Ω T) (g + k : Iterated Ω T) T := by
  unfold Represents at hg hk ⊢
  filter_upwards [hg, hk, Lp.coeFn_add g k, Measure.ae_ae_of_ae_prod (Lp.coeFn_add F G)]
    with t ht ht' hsum hfg
  rw [hsum, Pi.add_apply]
  filter_upwards [ht, ht', hfg, Lp.coeFn_add (g t) (k t)] with x hx hx' hfg' hsum'
  simp only [hsum', hfg', Pi.add_apply, hx, hx']

theorem Represents.smul {F : Joint Ω T} {g : Iterated Ω T} (c : ℝ)
    (hg : Represents F g T) :
    Represents (c • F : Joint Ω T) (c • g : Iterated Ω T) T := by
  unfold Represents at hg ⊢
  filter_upwards [hg, Lp.coeFn_smul c g, Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c F)]
    with t ht hsm hcf
  rw [hsm, Pi.smul_apply]
  filter_upwards [ht, hcf, Lp.coeFn_smul c (g t)] with x hx hcf' hsm'
  simp only [hsm', hcf', Pi.smul_apply, hx]

/-- Currying is linear and preserves the full force norm. -/
def toIterated (Ω : Set Plane) (T : ℝ) : Joint Ω T →ₗᵢ[ℝ] Iterated Ω T where
  toFun F := (exists_iterated F).choose
  map_add' F G := Represents.unique (exists_iterated (F + G)).choose_spec
    (Represents.add (exists_iterated F).choose_spec (exists_iterated G).choose_spec)
  map_smul' c F := Represents.unique (exists_iterated (c • F)).choose_spec
    (Represents.smul c (exists_iterated F).choose_spec)
  norm_map' F := Represents.norm_eq (exists_iterated F).choose_spec

theorem toIterated_sample (F : Joint Ω T) :
    Represents F (toIterated Ω T F) T := (exists_iterated F).choose_spec

/-- The force can also be supplied as a raw measurable function on the cylinder. -/
theorem of_memLp {F : ℝ × Plane → Vec} (hf : MemLp F 2 (product Ω T)) :
    ∃ g : Iterated Ω T, Represents F g T ∧ ‖g‖ = (eLpNorm F 2 (product Ω T)).toReal := by
  refine ⟨toIterated Ω T (hf.toLp F), ?_, ?_⟩
  · have h := toIterated_sample (hf.toLp F)
    unfold Represents at h ⊢
    filter_upwards [h, Measure.ae_ae_of_ae_prod hf.coeFn_toLp] with t ht ht'
    exact ht.trans ht'
  · rw [LinearIsometry.norm_map, Lp.norm_toLp]


private theorem indicator_mem_range (q : H Ω) {s : Set ℝ} (hs : MeasurableSet s)
    (hμ : time T s ≠ ∞) :
    indicatorConstLp 2 hs hμ q ∈ Set.range (toIterated Ω T) := by
  let u : Set (ℝ × Plane) := Prod.fst ⁻¹' s
  let F : ℝ × Plane → Vec := u.indicator fun p => q p.2
  have hF : MemLp F 2 (product Ω T) :=
    ((Lp.memLp q).comp_snd (time T)).indicator (measurable_fst hs)
  refine ⟨hF.toLp F, Represents.unique (toIterated_sample _) ?_⟩
  have he : ⇑(indicatorConstLp 2 hs hμ q) =ᵐ[time T] s.indicator (fun _ => q) :=
    indicatorConstLp_coeFn
  unfold Represents
  filter_upwards [he, Measure.ae_ae_of_ae_prod hF.coeFn_toLp] with t ht ht'
  rw [ht]
  apply EventuallyEq.trans _ (EventuallyEq.symm ht')
  by_cases hts : t ∈ s
  · simp [F, u, hts]
  · rw [Set.indicator_of_notMem hts]
    filter_upwards [Lp.coeFn_zero Vec 2 (space Ω)] with x hx
    rw [hx]
    simp [F, u, hts]

/-- Simple time functions are in the range and the isometry has closed range. -/
theorem toIterated_surjective (Ω : Set Plane) (T : ℝ) :
    Function.Surjective (toIterated Ω T) := by
  refine Lp.induction (p := 2) (μ := time T) (E := H Ω) (by simp)
    (fun g => g ∈ Set.range (toIterated Ω T)) ?_ ?_ ?_
  · intro q s hs hμ
    exact indicator_mem_range q hs hμ.ne
  · rintro f g hf hg _ ⟨F, hF⟩ ⟨G, hG⟩
    exact ⟨F + G, by rw [map_add, hF, hG]⟩
  · exact (toIterated Ω T).isometry.isClosedEmbedding.isClosed_range

/-- A linear isometric equivalence between the two presentations of the force.
The inverse constructs a jointly measurable representative of the Bochner class. -/
def equiv (Ω : Set Plane) (T : ℝ) : Joint Ω T ≃ₗᵢ[ℝ] Iterated Ω T :=
  LinearIsometryEquiv.ofSurjective (toIterated Ω T) (toIterated_surjective Ω T)

theorem equiv_sample (F : Joint Ω T) :
    ∀ᵐ t ∂time T, ∀ᵐ x ∂space Ω, equiv Ω T F t x = F (t, x) :=
  toIterated_sample F

theorem symm_sample (g : Iterated Ω T) :
    ∀ᵐ t ∂time T, ∀ᵐ x ∂space Ω, g t x = (equiv Ω T).symm g (t, x) := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using equiv_sample ((equiv Ω T).symm g)

theorem equiv_norm (F : Joint Ω T) : ‖equiv Ω T F‖ = ‖F‖ :=
  (equiv Ω T).norm_map F

theorem symm_norm (g : Iterated Ω T) : ‖(equiv Ω T).symm g‖ = ‖g‖ :=
  (equiv Ω T).symm.norm_map g


/-- Entry point for the bounded-domain control results. The time function has
the precise Bochner integrability required there and represents the prescribed
force on the original space-time cylinder. -/
theorem of_cylinder {F : ℝ × Plane → Vec}
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T ×ˢ Ω))) :
    ∃ g : ℝ → H Ω, MemLp g 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict Ω, g t x = F (t,x)) ∧
      eLpNorm g 2 (volume.restrict (Ioo 0 T)) =
        eLpNorm F 2 (volume.restrict (Ioo 0 T ×ˢ Ω)) := by
  rw [← product_eq_restrict] at hf ⊢
  obtain ⟨g, hg, hn⟩ := of_memLp hf
  refine ⟨g, Lp.memLp g, hg, ?_⟩
  rw [← Lp.enorm_def g, ← Lp.enorm_toLp hf, enorm_eq_iff_norm_eq, Lp.norm_toLp]
  exact hn

/-- Conversely, a force in the main theorem has a jointly measurable
representative on the cylinder, with exactly the same norm. -/
theorem to_cylinder {g : ℝ → H Ω} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    ∃ F : ℝ × Plane → Vec, StronglyMeasurable F ∧
      MemLp F 2 (volume.restrict (Ioo 0 T ×ˢ Ω)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict Ω, g t x = F (t,x)) ∧
      eLpNorm g 2 (volume.restrict (Ioo 0 T)) =
        eLpNorm F 2 (volume.restrict (Ioo 0 T ×ˢ Ω)) := by
  rw [← product_eq_restrict]
  let F := (equiv Ω T).symm (hg.toLp g)
  refine ⟨F, Lp.stronglyMeasurable F, Lp.memLp F, ?_, ?_⟩
  · filter_upwards [hg.coeFn_toLp, symm_sample (hg.toLp g)] with t ht ht'
    rw [← ht]
    exact ht'
  · rw [← Lp.enorm_toLp hg, ← Lp.enorm_def F, enorm_eq_iff_norm_eq]
    exact (symm_norm (hg.toLp g)).symm

end SingleControl.ForceFubini
