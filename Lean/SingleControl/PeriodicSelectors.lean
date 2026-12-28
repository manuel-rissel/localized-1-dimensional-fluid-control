module

public import SingleControl.PeriodicNonlinear

/-!
# Continuous control families on the torus

Proposition 3.3 chooses a continuous family of controls with a common
support window. We keep those same coefficients while passing through
the final interval of free evolution.
-/

@[expose] public noncomputable section
namespace SingleControl.Periodic

open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.SobolevObservations (H forget variations)
open ControlFoundations.ForcedTerminal (observePhase forget_phase difference_mem)
open ControlFoundations.WeakGluing (join join_solution join_terminal join_left join_right)
open Planar.FiniteControls (total Reach reached_mean energy_data)
open Planar.PeriodicData (Energy)
open Planar.Periodic (V lowerSpace forget_lowerSpace)
open Planar.Approximation Planar.Approximation.Periodic
open scoped Topology ContDiff

attribute [local irreducible] TorusSobolev.HasOrder

variable {ι : Type} [Fintype ι] {G : ι → C(Torus,Plane)}
  {r m : ℕ} {x : L2} {f : ℝ → L2} {ν T b ε : ℝ}
  {P : Type} [MetricSpace P] [CompactSpace P]
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- Choose a single switch time before prescribing the control accuracy.
The output map agrees with the actual free evolution on every energy input. -/
private theorem free_switch (hle : r ≤ m) (hm : 1 ≤ m) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemL2Hs (m-1) T f) (hr : ∀ᵐ t ∂τ, IsReal (f t))
    (x : L2) {D : Set (Vorticity m)} (hD : IsCompact D) (hε : 0 < ε) :
    ∃ b ∈ Ioo 0 T, ∃ A : C(Energy,V r),
      (∀ w ∈ D, dist (A (comparison m x f b w)).val
        (translate (base hle x f T) (variation hle w)) < ε) ∧
      ∀ z : Energy, ∃ u, Solution ν (T-b) z.val (fun t => f (b+t)) u ∧
        forget r (A z).val = u (T-b) := by
  obtain ⟨S,hi,hsol,hc,_⟩ := Planar.Extras.TorusJoint.lemma_A_1_iii hm hν hT hf hr
  obtain ⟨b,hb,hnear⟩ := choose_switch hle hT hf hi hc x hD hε
  obtain ⟨A,_,hA⟩ := Planar.PeriodicData.lemma_3_2_i hm le_rfl hν hb.1.le hb.2 le_rfl hf hr
  let Z : C(Energy,H r) := ⟨fun z => lowerSpace hle (A z).val,
    (lowerSpace hle).continuous.comp (continuous_subtype_val.comp A.continuous)⟩
  have hd := sub_pos.mpr hb.2
  have hZ (z : Energy) (u : ℝ → L2) (h : Solution ν (T-b) z.val (fun t => f (b+t)) u) :
      forget r (Z z) = u (T-b) := (forget_lowerSpace hle _).trans ((hA z).2 u h)
  have hv (z : Energy) : Z z ∈ V r := by
    obtain ⟨u,hu⟩ := (hA z).1
    change Velocity (forget r (Z z))
    rw [hZ z u hu]
    exact hu.solenoidal _ (right_mem_Icc.mpr hd.le)
  refine ⟨b,hb,⟨fun z => ⟨Z z,hv z⟩,Z.continuous.subtype_mk _⟩,?_,?_⟩
  · intro w hw
    obtain ⟨u,hs,he'⟩ := hsol b T hb.1.le hb.2 le_rfl (family m x f b w)
    have hj := he' (T-b) (right_mem_Icc.mpr hd.le)
    rw [add_sub_cancel] at hj
    have hz : Z (comparison m x f b w) = observePhase hle (S T b (family m x f b w)) := by
      apply Subtype.ext
      exact (hZ (comparison m x f b w) u hs).trans (hj.trans (forget_phase _ _).symm)
    change dist (Z (comparison m x f b w)) _ < ε
    rw [hz]
    exact hnear w hw
  · intro z
    obtain ⟨u,hu⟩ := (hA z).1
    exact ⟨u,hu,hZ z u hu⟩

private theorem join_selected (hb : b ∈ Ioo 0 T) {α : ι → ℝ → ℝ}
    (hs : ∀ i, tsupport (α i) ⊆ Iic b) {w u : ℝ → L2}
    (hw : Solution ν b x (total f G α) w)
    (hu : Solution ν (T-b) (w b) (fun t => f (b+t)) u) :
    ∃ y, Solution ν T x (total f G α) y ∧ y T = u (T-b) := by
  have hd := sub_pos.mpr hb.2
  have hj := join_solution hb.1 hd hw hu
  have hj' : join b (total f G α) (fun t => f (b+t)) = total f G α := by
    funext t
    rcases le_or_gt t b with ht|ht
    · exact join_left _ _ ht
    have hz (i : ι) : α i t = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => ht.not_ge (hs i h))
    rw [join_right _ _ ht,add_sub_cancel]
    simp [total,hz]
  have ht := join_terminal b (T-b) hd w u
  rw [hj',add_sub_cancel] at hj
  rw [add_sub_cancel] at ht
  exact ⟨_,hj,ht⟩

/-- Keep the chosen controls and their smooth dependence when the
endpoint is propagated to the terminal time. -/
private theorem selected_endpoints (hν : 0 < ν) (hb : b ∈ Ioo 0 T)
    (hx : Velocity x) (hf : MemL2Hs 0 T f) (hr : ∀ᵐ t ∂τ, IsReal (f t))
    (hu : Hypothesis G m ν T x f)
    {D : Set (Vorticity m)} (hD : TestSet D) (A : C(Energy,V r))
    (hA : ∀ z : Energy, ∃ u, Solution ν (T-b) z.val (fun t => f (b+t)) u ∧
      forget r (A z).val = u (T-b)) (hε : 0 < ε) :
    ∃ a ∈ Ioo 0 b, ∃ α : D → ι → ℝ → ℝ, SignalsOn T a b α ∧ ∃ y : C(D,V r),
      ∀ p : D, (∃ u, Solution ν T x (total f G (α p)) u ∧ forget r (y p).val = u T) ∧
        dist (y p) (A (comparison m x f b p.val)) < ε := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD.1
  let Z : C(D,Energy) := ⟨fun z => comparison m x f b z,
    (comparison m x f b).continuous.comp continuous_subtype_val⟩
  have hc : Continuous (fun U : C(D,Energy) => A.comp U) :=
    ContinuousMap.continuous_postcomp A
  obtain ⟨γ,hγ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := Z)) _ hε
  obtain ⟨a,ha,α,hα,h⟩ := hu b hb _ (mul_pos period_pos hγ) D hD
  have hs := hα.extend ha.1 hb.2
  obtain ⟨U,hU⟩ := controlled_map hν hb hx hf hr ha.1 hs G
  have hclose : dist U Z < γ := by
    refine (ContinuousMap.dist_lt_iff hγ).mpr fun p => ?_
    obtain ⟨u,hs',he⟩ := h p
    change dist (U p).val (comparison m x f b p.val).val < γ
    rw [dist_eq_norm,hU p u hs',comparison_value,← sub_sub]
    exact (mul_lt_mul_iff_right₀ period_pos).mp he
  refine ⟨a,ha,α,hα,A.comp U,fun p => ⟨?_,(ContinuousMap.dist_lt_iff hε).mp (hd hclose) p⟩⟩
  obtain ⟨u,hs',_⟩ := h p
  obtain ⟨w,hw,he⟩ := hA (U p)
  rw [hU p u hs'] at hw
  obtain ⟨y,hy,ht⟩ := join_selected hb
    (fun i => (hs.support p i).trans Icc_subset_Iic_self) hs' hw
  exact ⟨y,hy,he.trans ht.symm⟩

/-- Proposition 3.3, compact families. For every continuous compact
family of admissible terminal velocities, the same window [a,b] works
for every coefficient and every parameter. Each time derivative depends
continuously on the parameter in the uniform norm on [0,T]. -/
theorem proposition_3_3_family (hν : 0 < ν) (hT : 0 < T) (hx : Velocity x)
    (hf : MemL2Hs (max 1 r - 1) T f) (hr : ∀ᵐ t ∂τ, IsReal (f t))
    (hG : ∀ i, mean (toL2 (G i)) = 0) (hu : Hypothesis G (max 1 r) ν T x f)
    (v : C(P,V r))
    (hv : ∀ p, mean (forget r (v p).val) = mean x + ∫ t in (0:ℝ)..T, mean (f t))
    (hε : 0 < ε) :
    ∃ b ∈ Ioo 0 T, ∃ a ∈ Ioo 0 b, ∃ α : P → ι → ℝ → ℝ, SignalsOn T a b α ∧
      ∃ y : C(P,V r),
        (∀ p, (∃ u, Solution ν T x (total f G (α p)) u ∧ forget r (y p).val = u T) ∧
          mean (forget r (y p).val) = mean (forget r (v p).val)) ∧
        (⨆ p, ENNReal.ofReal
          (hsNorm r (forget r (y p).val - forget r (v p).val))) < ENNReal.ofReal ε := by
  let hle := le_max_right 1 r
  let B := base hle x f T
  have hmem (p : P) : (v p).val - B ∈ variations r :=
    difference_mem (v p).property (base_velocity hle)
      (by rw [base_value]; exact (constant_mean _ (v p).property (hv p)).symm)
  let q : C(P,variations r) :=
    ⟨fun p => ⟨(v p).val - B,hmem p⟩,
      ((continuous_subtype_val.comp v.continuous).sub continuous_const).subtype_mk _⟩
  let δ := ε/2/period
  have hδ := div_pos (half_pos hε) period_pos
  have hh := half_pos hδ
  have hq := half_pos hh
  obtain ⟨w,hD,hw⟩ := finite_lift (variation hle) (dense_variation hle) q hh
  let wk : C(P,range w) := ⟨fun p => ⟨w p,p,rfl⟩,w.continuous.subtype_mk _⟩
  obtain ⟨b,hb,A,hnear,hA⟩ := free_switch hle (le_max_left 1 r) hν hT hf hr x hD.1 hq
  obtain ⟨a,ha,α,hα,y,hy⟩ :=
    selected_endpoints hν hb hx (energy_data hf) hr hu hD A hA hq
  refine ⟨b,hb,a,ha,α ∘ wk,?_,y.comp wk,?_,?_⟩
  · refine ⟨fun p => hα.smooth (wk p),fun p => hα.support (wk p),fun i n => ?_⟩
    obtain ⟨g,hg⟩ := hα.continuous i n
    exact ⟨g.comp wk,fun p => hg (wk p)⟩
  · intro p
    obtain ⟨u,hs,he⟩ := (hy (wk p)).1
    refine ⟨⟨u,hs,he⟩,?_⟩
    have hreach : Reach G ν f 0 T x (forget r (y (wk p)).val) := by
      simp only [Reach,sub_zero,zero_add]
      exact ⟨α (wk p),(hα.extend ha.1 hb.2).admissible ha.1 hb.2 (wk p),u,hs,he.symm⟩
    exact (reached_mean hT hx (energy_data hf) hr hG hreach).2.trans (hv p).symm
  · refine lt_of_le_of_lt (b := ENNReal.ofReal (ε/2)) (iSup_le fun p => ?_)
      ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
    let z := translate B (variation hle (w p))
    have h₁ : dist (y (wk p)).val z < δ/2 :=
      (dist_triangle _ (A (comparison (max 1 r) x f b (w p))).val _).trans_lt
        ((add_lt_add (hy (wk p)).2 (hnear _ (wk p).property)).trans_eq (add_halves _))
    have he : translate B (q p) = (v p).val := add_sub_cancel _ _
    have h₂ : dist z (v p).val < δ/2 := by
      rw [← he, (translate_isometry B).dist_eq]
      exact hw p
    have hlt : dist (y (wk p)).val (v p).val < δ :=
      (dist_triangle _ z _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves _))
    rw [dist_eq_norm] at hlt
    apply ENNReal.ofReal_le_ofReal
    rw [← map_sub,SobolevObservations.hsNorm_eq,mul_comm]
    exact ((lt_div_iff₀ period_pos).mp hlt).le

open PhysicalMean (physicalMean)
open PhysicalObservations (representativeField)

/-- Uniform approximation by one continuous family of scalar controls for
the fixed formula (2.1). The force, viscosity and initial state stay fixed. -/
theorem profile_family {W : C(Torus,Plane)} {z : Plane} {a : ℝ} (ha : 0 < a)
    (hi : InjOn toTorus {x : Plane | ActuatorFormula.radius (x-z) ≤ 3*a})
    (hw : Formula W z a)
    (hν : 0 < ν) (hT : 0 < T) (hx : Velocity x)
    (hf : MemL2Hs (max 1 r - 1) T f) (hr : ∀ᵐ t ∂τ, IsReal (f t))
    (v : C(P,V r))
    (hv : ∀ p, mean (forget r (v p).val) = mean x + ∫ t in (0:ℝ)..T, mean (f t))
    (hε : 0 < ε) :
    ∃ b ∈ Ioo 0 T, ∃ d ∈ Ioo 0 b, ∃ α : P → ℝ → ℝ,
      (∀ p, ContDiff ℝ ∞ (α p) ∧ HasCompactSupport (α p) ∧ tsupport (α p) ⊆ Icc d b) ∧
      (∀ n, ∃ g : C(P,C(Icc (0:ℝ) T,ℝ)), ∀ p t, g p t = iteratedDeriv n (α p) t) ∧
      ∃ y : C(P,V r),
        (∀ p, ∃ u, StrongSolution ν T r x (fun t => f t + α p t • toL2 W) u ∧
          (∀ t ∈ Icc 0 T, mean (u t) = mean x + ∫ s in (0:ℝ)..t, mean (f s)) ∧
          forget r (y p).val = u T) ∧
        (⨆ p, ENNReal.ofReal
          (hsNorm r (forget r (y p).val - forget r (v p).val))) < ENNReal.ofReal ε := by
  let q := period⁻¹ • z
  have hb := div_pos ha period_pos
  let g := fun _ : Unit => ScalarForcing.repeated q hb 0
  have hz : physicalMean (ScalarForcing.repeated q hb 0) = 0 :=
    Localized.pair_span_mean q hb _ ((PhysicalActuatorCoefficients.physicalSpan
      (Localized.pair q hb)).add_mem (Submodule.subset_span (mem_range_self 0))
      (Submodule.subset_span (mem_range_self 1)))
  let A : Planar.FixedMean.Data (fun i => representativeField (g i)) ν T f :=
    ⟨hν,hT,energy_data hf,hr,fun _ => Planar.FiniteControls.mean_representative hz⟩
  have hu := A.hypothesis_of_physical hx (le_max_left 1 r)
    (Planar.FixedMean.physical_availability A
      (fun _ => ScalarForcing.repeated_solenoidal q hb 0) (fun _ => hz)
      (Planar.ContinuousControls.embedded_saturation hb (flat_of_chart ha hi)) x)
  obtain ⟨b,hb',d,hd,α,hα,y,hy,he⟩ := proposition_3_3_family hν hT hx hf hr A.zero hu v hv hε
  refine ⟨b,hb',d,hd,fun p => α p (),fun p => ⟨hα.smooth p (),?_,hα.support p ()⟩,
    hα.continuous (),y,fun p => ?_,he⟩
  · exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hα.support p ())
  · obtain ⟨u,hs,hfinal⟩ := (hy p).1
    have ho : InjOn toTorus (Planar.Interior.Shifts.disk z (3*a)) :=
      hi.mono fun x hx => ((mem_disk_iff ha z x).mp hx).le
    have hW := (Planar.ContinuousControls.theorem_2_3_physical ha ho).1
    have hsame : W = representativeField (g ()) := hw.unique (formula_of_embedded ha hi hW)
    have ht : total f (fun i => representativeField (g i)) (α p) =
        (fun t => f t + α p () t • toL2 W) := by
      funext t
      rw [hsame]
      simp [total]
    rw [ht] at hs
    have hsm : IsSmooth W := by rw [hsame]; exact hW.smooth
    have hm : mean (toL2 W) = 0 := by rw [hsame]; exact A.zero ()
    exact ⟨u,strong_solution hν hT hf hr hsm (hα.smooth p ()).continuous hs,
      controlled_mean hx hf hr hm hs,hfinal⟩

end SingleControl.Periodic
