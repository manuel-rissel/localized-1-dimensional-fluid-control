module
public import SingleControl.Theorems.Reflection
public import SingleControl.HeightTopology

/-! # A single linear combination for nonlinear matching

Dividing the normal flux and trace by the same nonzero mass changes
the budget for the primitive by its absolute value. The normalization
is reversed on the actual weak solution, including both boundary data.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet LocalizedBoundary MeasureTheory Planar.InletProof
open SingleControl.HeightTopology (combinedEnd combinedSteering BoundedRatio
  denormalize scaled_admissible)
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}
    {φ q α : ℝ → ℝ} {T t b ζ m : ℝ}

theorem admissible_of_sup (ha : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hs : tsupport α ⊆ Ioo b T) (hz : (∫ t in (0:ℝ)..T, α t) = 0)
    (hu : sSup ((fun t => |∫ s in (0:ℝ)..t, α s|) '' Icc 0 T) < ζ) :
    Wall.Admissible T b ζ α := by
  have hi : Continuous (fun t => ∫ s in (0:ℝ)..t, α s) :=
    intervalIntegral.continuous_primitive ha.continuous.intervalIntegrable 0
  exact ⟨ha,hc,hs,hz,fun s he =>
    lt_of_le_of_lt (le_csSup (isCompact_Icc.image hi.abs).bddAbove (mem_image_of_mem _ he)) hu⟩

/-- Both uniform steering and the individual C¹ conclusion, including
all linear functionals irrespective of their rank. -/
def Combined (p : Densities c) (q φ : ℝ → ℝ) (t : ℝ) : Prop :=
  combinedSteering p q φ t ∧
  ∀ ν T b ε ζ : ℝ, 0 < ν → 0 ≤ b → b < T → 0 < ε → 0 < ζ →
    ∀ x ∈ Solenoidal Ω, ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Ioo 0 T)) →
    ∀ k : ℕ, 1 ≤ k → ∀ (G : X Ω → EuclideanSpace ℝ (Fin k)) (v : X Ω)
      (U : Set (X Ω)), U ∈ 𝓝 v → ContDiffOn ℝ 1 G U →
      Function.Surjective (fderiv ℝ G v) →
    ∃ α, Wall.Admissible T b ζ α ∧ ∃ y, combinedEnd p q φ t ν T x F α y ∧
      y ∈ U ∧ ‖y-v‖ < ε ∧ G y = G v

theorem combined_of_test (dom : Domain Ω Γ) (hm : m ≠ 0)
    (hf : ∀ z, flux r z = (q z + t * flux p z)/m) (hφ : Trace c φ)
    (ht : InletTest r (fun z => φ z / m)) : Combined p q φ t := by
  have hφ' : Trace c (fun z => φ z / m) := ⟨hφ.smooth.div_const _,
    fun z hz => by simp only [hφ.off _ hz,zero_div]⟩
  refine ⟨HeightTopology.combined_of_test dom hm hf hφ ht,?_⟩
  intro ν T b ε ζ hν hb hT hε hζ x hx F hF k hk G v U hU hG hs
  obtain ⟨α,u,y,ha,hc,hw,hz,hu,hi,hf',hy,he,heq⟩ :=
    (inlet_test dom hφ' ht).2.2 ν T b ε (ζ*|m|) hν hb hT hε
      (mul_pos hζ (abs_pos.mpr hm)) x hx F hF k hk G v U hU hG hs
  exact ⟨_,scaled_admissible hm (admissible_of_sup ha hc hw hz hu),y,
    denormalize hf ⟨u,hi,hf'⟩,hy,he,heq⟩

/-- Corollary 7.4. Outside one countable set every nonzero trace works.
For a fixed trace there is at most one admissible exception. -/
theorem corollary_7_4 (dom : Domain Ω Γ) (hq : OnArcs c q) (hz : (∫ z, q z) = 0)
    (hm : StrictMonoOn (q / flux p) (Ioo 0 c.L) ∨ StrictAntiOn (q / flux p) (Ioo 0 c.L)) :
    (∀ φ, Trace c φ → φ ≠ 0 →
      {t : {t // Inlet.Admissible p q t} | ¬ Combined p q φ t.val}.Subsingleton) ∧
    {t : {t // Inlet.Admissible p q t} |
      ∃ φ, Trace c φ ∧ φ ≠ 0 ∧ ¬ Combined p q φ t.val}.Countable := by
  obtain ⟨m,P,hn,hf,ho,hc⟩ := Inlet.fixed_combination hq hz hm
  constructor
  · intro φ ht hne i hi j hj
    exact ho φ ht hne (x := i) (y := j) (fun h => hi (combined_of_test dom (hn i) (hf i) ht h))
      (fun h => hj (combined_of_test dom (hn j) (hf j) ht h))
  apply hc.mono
  rintro i ⟨φ,ht,hne,h⟩
  exact ⟨φ,ht,hne,fun h' => h (combined_of_test dom (hn i) (hf i) ht h')⟩

theorem good_combination (dom : Domain Ω Γ) (hq : OnArcs c q) (hz : (∫ z, q z) = 0)
    (hb : BoundedRatio p q)
    (hm : StrictMonoOn (q / flux p) (Ioo 0 c.L) ∨ StrictAntiOn (q / flux p) (Ioo 0 c.L))
    (ht : Trace c φ) (hn : φ ≠ 0) :
    ∃ t : ℝ, Inlet.Admissible p q t ∧ Combined p q φ t := by
  obtain ⟨C,hC⟩ := hb.large
  obtain ⟨s,hs⟩ := exists_gt C
  obtain ⟨t,hs'⟩ := exists_gt s
  have ha := hC s hs
  have ha' := hC t (hs.trans hs')
  by_contra h
  have hbad (x : ℝ) (hx : Inlet.Admissible p q x) : ¬ Combined p q φ x :=
    fun hw => h ⟨x,hx,hw⟩
  have he := (corollary_7_4 dom hq hz hm).1 φ ht hn
    (x := ⟨s,ha⟩) (y := ⟨t,ha'⟩) (hbad s ha) (hbad t ha')
  exact hs'.ne (congrArg Subtype.val he)

/-- Independent controls for all data and all admissible local observations. -/
def Independent (p : Densities c) (q φ : ℝ → ℝ) : Prop :=
  ∀ ν T b ε ζ : ℝ, 0 < ν → 0 ≤ b → b < T → 0 < ε → 0 < ζ →
    ∀ x ∈ Solenoidal Ω, ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Ioo 0 T)) →
    ∀ k : ℕ, 1 ≤ k → ∀ (G : X Ω → EuclideanSpace ℝ (Fin k)) (v : X Ω)
      (U : Set (X Ω)), U ∈ 𝓝 v → ContDiffOn ℝ 1 G U →
      Function.Surjective (fderiv ℝ G v) →
    ∃ α β, Wall.Admissible T b ζ α ∧ Wall.Admissible T b ζ β ∧
      ∃ s : Trajectory p q φ ν T F α β, s.U 0 = x ∧
      ∃ y, s.U T = val Ω y ∧ y ∈ U ∧ ‖y-v‖ < ε ∧ G y = G v

theorem independent_of_combined (h : Combined p q φ t) :
    Independent p q φ := by
  intro ν T b ε ζ hν hb hT hε hζ x hx F hf k hk G v U hU hG hsG
  have hd : 0 < |t| + 1 := by positivity
  obtain ⟨α,ha,y,⟨s,hs,hf'⟩,hyu,hy,hL⟩ := h.2 ν T b ε (ζ / (|t| + 1))
    hν hb hT hε (div_pos hζ hd) x hx F hf k hk G v U hU hG hsG
  refine ⟨_,α,?_,?_,s,hs,y,hf',hyu,hy,hL⟩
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

theorem independent_iff (dom : Domain Ω Γ) (hq : OnArcs c q) (hz : (∫ z, q z) = 0)
    (hb : BoundedRatio p q)
    (hm : StrictMonoOn (q / flux p) (Ioo 0 c.L) ∨ StrictAntiOn (q / flux p) (Ioo 0 c.L))
    (ht : Trace c φ) : Independent p q φ ↔ φ ≠ 0 := by
  refine ⟨?_,fun hn => independent_of_combined
    (good_combination dom hq hz hb hm ht hn).choose_spec.2⟩
  intro h he
  subst φ
  let v := Wall.KOne dom
  have hn : v ≠ 0 := fun h => Wall.KOne_ne_zero dom ((congrArg (val Ω) h).trans (map_zero _))
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let L := (ContinuousLinearMap.toSpanSingleton ℝ e).comp
    ((innerSL ℝ (val Ω v)).comp (val Ω))
  have hL : Function.Surjective (fderiv ℝ L v) := by
    rw [L.hasFDerivAt.fderiv]
    exact onto_pair v (Wall.KOne_ne_zero dom)
  obtain ⟨α,β,ha,hb',s,hs,y,hy,_,hd,_⟩ :=
    h 1 1 0 ‖v‖ 1 one_pos le_rfl one_pos (norm_pos_iff.mpr hn) one_pos
      0 (Solenoidal Ω).zero_mem 0 MemLp.zero 1 le_rfl L v univ univ_mem L.contDiff.contDiffOn hL
  have hz' := (HeightTopology.Flow.rest dom hq hz hb s one_pos
    ⟨ha.smooth,ha.compact,by rw [sub_self]; exact ha.support⟩
    ⟨hb'.smooth,hb'.compact,by rw [sub_self]; exact hb'.support⟩ hs).2 zero_le_one
  have hy' := val_injective dom.isOpen ((hy.symm.trans hz').trans (map_zero _).symm)
  rw [hy',zero_sub,norm_neg] at hd
  exact lt_irrefl _ hd

end SingleControl.Theorems
