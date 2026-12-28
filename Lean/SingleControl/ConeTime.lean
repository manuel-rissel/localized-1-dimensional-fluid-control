module
public import SingleControl.ConeDirections
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Smooth nonnegative time coefficients for a closed cone -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal
set_option maxHeartbeats 720000

namespace Time

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {ν : Measure ℝ} [IsFiniteMeasure ν] {S : Set X} {E U : Set ℝ}

/-- Smooth nonnegative time multiples of a compatible spatial generator. -/
def atoms (ν : Measure ℝ) (U : Set ℝ) (S : Set X) : Set (Lp X 2 ν) :=
  {u | ∃ x ∈ S, ∃ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ t, g t ∈ Icc (0:ℝ) 1) ∧
    HasCompactSupport g ∧ tsupport g ⊆ U ∧ ⇑u =ᵐ[ν] fun t => g t • x}

def stamp (ν : Measure ℝ) [IsFiniteMeasure ν] (hE : MeasurableSet E) :
    X →L[ℝ] Lp X 2 ν := by
  let L : X →ₗ[ℝ] Lp X 2 ν :=
    { toFun := fun x => indicatorConstLp 2 hE (measure_ne_top ν E) x
      map_add' := fun _ _ => indicatorConstLp_add.symm
      map_smul' := by
        intro a x
        apply Lp.ext
        let u := indicatorConstLp 2 hE (measure_ne_top ν E) x
        filter_upwards [indicatorConstLp_coeFn (c := a • x) (hs := hE)
          (hμs := measure_ne_top ν E) (p := 2), Lp.coeFn_smul a u,
          indicatorConstLp_coeFn (c := x) (hs := hE) (hμs := measure_ne_top ν E) (p := 2)]
          with t h₁ h₂ h₃
        change u t = _ at h₃
        change indicatorConstLp 2 hE (measure_ne_top ν E) (a • x) t = (a • u) t
        rw [h₁,h₂,Pi.smul_apply,h₃]
        by_cases h : t ∈ E <;> simp [h] }
  refine L.mkContinuous (ν.real E ^ (1/(2:ℝ≥0∞).toReal)) ?_
  intro x
  rw [mul_comm]
  exact norm_indicatorConstLp_le (hs := hE) (hμs := measure_ne_top ν E)

theorem stamp_ae (hE : MeasurableSet E) (x : X) :
    ⇑(stamp ν hE x) =ᵐ[ν] E.indicator (fun _ => x) :=
  indicatorConstLp_coeFn (hs := hE) (hμs := measure_ne_top ν E)

theorem stamp_small (hE : MeasurableSet E) (x : X) {δ : ℝ} (hδ : 0 < δ)
    (h : ν.real E ≤ δ^2) :
    ‖stamp ν hE x‖ ≤ ‖x‖ * δ := by
  apply (norm_indicatorConstLp_le (p := 2) (c := x) (hs := hE)
    (hμs := measure_ne_top ν E)).trans
  rw [ENNReal.toReal_ofNat,← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hδ.le,h⟩) (norm_nonneg _)

theorem smooth_bracket (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hE : MeasurableSet E) (hU : IsOpen U) (hsub : E ⊆ U)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g : ℝ → ℝ) (A : Set ℝ), ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ t, g t ∈ Icc (0:ℝ) 1) ∧
      HasCompactSupport g ∧ tsupport g ⊆ U ∧ MeasurableSet A ∧ ν.real A ≤ δ^2 ∧
      ∀ t, t ∉ A → g t = E.indicator (fun _ => (1:ℝ)) t := by
  let e := ENNReal.ofReal (δ^2/2)
  have he : e ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨O,hEO,hO,_,h₁⟩ := hE.exists_isOpen_sdiff_lt (measure_ne_top ν E) he
  obtain ⟨K,hKE,hK,h₂⟩ := hE.exists_isCompact_sdiff_lt (measure_ne_top ν E) he
  obtain ⟨V,hV,hKV,hVU,hVc⟩ := exists_open_between_and_isCompact_closure hK
    (hO.inter hU) (hKE.trans (subset_inter hEO hsub))
  obtain ⟨g,hg,hb,hs,hg'⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    hV hK.isClosed hKV
  have hsg : tsupport g = closure V := congrArg closure hs
  refine ⟨g,O \ K,hg,fun _ => hb (mem_range_self _),show IsCompact (tsupport g) from hsg.symm ▸ hVc,
    hsg.subset.trans (hVU.trans inter_subset_right),
    hO.measurableSet.diff hK.measurableSet,?_,?_⟩
  · have hle : ν (O \ K) ≤ e + e :=
      (measure_mono (show O \ K ⊆ (O \ E) ∪ (E \ K) by grind)).trans
        ((measure_union_le _ _).trans (add_le_add h₁.le h₂.le))
    rw [show e+e = ENNReal.ofReal (δ^2) by
      unfold e; rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]] at hle
    simpa only [Measure.real, ENNReal.toReal_ofReal (sq_nonneg δ)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  · intro t ht
    by_cases h : t ∈ E
    · rw [indicator_of_mem h]
      exact (hg' t).mp (by by_contra h'; exact ht ⟨hEO h,h'⟩)
    · rw [indicator_of_notMem h]
      by_contra h'
      have hm : t ∈ Function.support g := h'
      rw [hs] at hm
      exact ht ⟨(hVU (subset_closure hm)).1,fun hk => h (hKE hk)⟩


theorem stamp_generator (ν : Measure ℝ) [IsFiniteMeasure ν] (hE : MeasurableSet E)
    (hU : IsOpen U) (hsub : E ⊆ U) {x : X} (hx : x ∈ S) :
    stamp ν hE x ∈ (ClosedCone.generated (atoms ν U S)).carrier := by
  let C := ClosedCone.generated (atoms ν U S)
  apply C.closed.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ := ε/(‖x‖+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨g,A,hg,hb,hc,hs,hA,hμ,he⟩ := smooth_bracket ν hE hU hsub hδ
  have hm : MemLp (fun t => g t • x) 2 ν := by
    apply MemLp.of_bound (hg.continuous.smul continuous_const).aestronglyMeasurable ‖x‖
    filter_upwards with t
    change ‖g t • x‖ ≤ ‖x‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb t).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb t).2
  let y := hm.toLp _
  have hy : y ∈ atoms ν U S := ⟨x,hx,g,hg,hb,hc,hs,hm.coeFn_toLp⟩
  refine ⟨y,fun _ h => h hy,?_⟩
  rw [dist_eq_norm]
  have hle : ‖stamp ν hE x - y‖ ≤ ‖stamp ν hA x‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (stamp ν hE x) y,stamp_ae (ν := ν) hE x,
      stamp_ae (ν := ν) hA x,hm.coeFn_toLp] with t h₁ h₂ h₃ h₄
    change y t = g t • x at h₄
    rw [h₁,Pi.sub_apply,h₂,h₃,h₄]
    by_cases ha : t ∈ A
    · rw [indicator_of_mem ha]
      by_cases ht : t ∈ E
      · rw [indicator_of_mem ht,← one_smul ℝ x,smul_smul,mul_one,← sub_smul,one_smul,
          norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hb t).2)]
        exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hb t).1)
      · rw [indicator_of_notMem ht,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,
          abs_of_nonneg (hb t).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hb t).2
    · rw [he t ha]
      by_cases ht : t ∈ E <;> simp [ht]
  have hε' : δ*(‖x‖+1) = ε := div_mul_cancel₀ _ (by positivity)
  exact (hle.trans (stamp_small hA x hδ hμ)).trans_lt (by linarith)

theorem stamp_cone (hE : MeasurableSet E) (hU : IsOpen U) (hu : ∀ᵐ t ∂ν, t ∈ U)
    {x : X} (hx : x ∈ (ClosedCone.generated S).carrier) :
    stamp ν hE x ∈ (ClosedCone.generated (atoms ν U S)).carrier := by
  let C := ClosedCone.generated (atoms ν U S)
  apply hx (C.preimage (stamp ν hE))
  intro y hy
  have h := hE.inter hU.measurableSet
  have he : stamp ν hE y = stamp ν h y := by
    apply Lp.ext
    filter_upwards [hu,stamp_ae (ν := ν) hE y,stamp_ae (ν := ν) h y] with t ht h₁ h₂
    rw [h₁,h₂]
    by_cases h : t ∈ E
    · rw [indicator_of_mem h,indicator_of_mem (show t ∈ E ∩ U from ⟨h,ht⟩)]
    · rw [indicator_of_notMem h,indicator_of_notMem (show t ∉ E ∩ U from fun hh => h hh.1)]
  change stamp ν hE y ∈ C.carrier
  rw [he]
  exact stamp_generator ν h hU inter_subset_right hy


theorem simple_cone (hU : IsOpen U) (hu : ∀ᵐ t ∂ν, t ∈ U)
    (s : SimpleFunc ℝ X) (hs : MemLp s 2 ν)
    (hx : ∀ t, s t ∈ (ClosedCone.generated S).carrier) :
    hs.toLp s ∈ (ClosedCone.generated (atoms ν U S)).carrier := by
  classical
  let v := fun y : ↥s.range => stamp ν (s.measurableSet_fiber y.val) y.val
  have hv (y : ↥s.range) : v y ∈ (ClosedCone.generated (atoms ν U S)).carrier := by
    have h : y.val ∈ (ClosedCone.generated S).carrier := by
      obtain ⟨t,ht⟩ := SimpleFunc.mem_range.mp y.property
      rw [← ht]
      exact hx t
    exact stamp_cone _ hU hu h
  have he : (∑ y, v y) = hs.toLp s := by
    apply Lp.ext
    have ha (y : ↥s.range) := stamp_ae (ν := ν) (s.measurableSet_fiber y.val) y.val
    filter_upwards [Lp.coeFn_finsetSum Finset.univ v,ae_all_iff.mpr ha,hs.coeFn_toLp]
      with t h₁ h₂ h₃
    rw [h₁,Finset.sum_apply,h₃]
    let y : ↥s.range := ⟨s t,s.mem_range_self t⟩
    rw [Finset.sum_eq_single y]
    · exact (h₂ y).trans (indicator_of_mem (show t ∈ s ⁻¹' {y.val} from rfl) _)
    · intro z _ hz
      have hz' : t ∉ s ⁻¹' {z.val} := fun h => hz (Subtype.ext (Eq.symm h))
      exact (h₂ z).trans (indicator_of_notMem hz' _)
    · simp
  rw [← he]
  exact (ClosedCone.generated _).sum hv

/-- Every square-integrable time-dependent correction in the closed
spatial cone is in the closure of finite smooth positive sums. -/
theorem dense (hU : IsOpen U) (hu : ∀ᵐ t ∂ν, t ∈ U)
    {F : Lp X 2 ν} (hF : ∀ᵐ t ∂ν, F t ∈ (ClosedCone.generated S).carrier) :
    F ∈ (ClosedCone.generated (atoms ν U S)).carrier := by
  borelize X
  let T := (range (⇑F) ∪ {0}) ∩ (ClosedCone.generated S).carrier
  have hz : (0:X) ∈ T := ⟨Or.inr rfl,(ClosedCone.generated _).zero⟩
  have : SeparableSpace T :=
    IsSeparable.separableSpace (IsSeparable.mono
      ((Lp.stronglyMeasurable F).isSeparable_range.union (finite_singleton _).isSeparable)
      inter_subset_left)
  have hm := (Lp.stronglyMeasurable F).measurable
  let s (n : ℕ) := SimpleFunc.approxOn _ hm T 0 hz n
  have hs (n : ℕ) : MemLp (s n) 2 ν :=
    SimpleFunc.memLp_approxOn hm (Lp.memLp F) hz MemLp.zero n
  have ht : Tendsto (fun n => (hs n).toLp (s n)) atTop (𝓝 F) := by
    have he := Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fi := atTop)
      (fun n => ⇑(s n)) hs _ (Lp.memLp F)
    rw [Lp.toLp_coeFn] at he
    apply he.mpr
    apply SimpleFunc.tendsto_approxOn_Lp_eLpNorm (p := 2) hm hz (by norm_num)
    · exact hF.mono fun t h => subset_closure ⟨Or.inl (mem_range_self _),h⟩
    · simpa only [sub_zero] using (Lp.memLp F).eLpNorm_lt_top
  apply (ClosedCone.generated _).closed.mem_of_tendsto ht
  exact Eventually.of_forall fun n => simple_cone hU hu (s n) (hs n)
    (fun t => (SimpleFunc.approxOn_mem hm hz n t).2)


end Time
end SingleControl.Cone
