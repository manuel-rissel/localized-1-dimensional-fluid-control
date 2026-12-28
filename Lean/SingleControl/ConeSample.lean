module
public import SingleControl.ConeProgram
public import SingleControl.PulseAveraging

/-! # Uniform sampling of finite effective traces on the pulse mesh -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Topology SingleControl.Pulse SingleControl.Pulse.ListData
open scoped ENNReal
set_option maxHeartbeats 720000

namespace Sampling
variable {K : Type} [TopologicalSpace K] [CompactSpace K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {ν : Measure ℝ} [IsFiniteMeasure ν] {m n : ℕ} {x y h width ε : ℝ}

/-- The modulus used in the sampling step is simultaneous for the
whole parameter set, including rates that vanish on some time slots. -/
theorem uniform (P : Program K m) (D : Fin m → X)
    (hc : ∀ j, Continuous (fun z : K × ℝ => P.g z.1 j z.2))
    (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : ℕ, x + n*h ≤ y → ∀ i : Fin n, ∀ t ∈ interval x h i,
      ∀ p, ‖(P.data p).averaged D x h i - ∑ j, P.g p j t • D j‖ < ε := by
  let M := ∑ j, ‖D j‖
  let η := ε / (M+1)
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hp : 0 < M+1 := by positivity
  have hη : 0 < η := div_pos hε hp
  have hall : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j : Fin m, ∀ t ∈ Icc x y, ∀ u ∈ Icc x y,
      |u-t| ≤ h → ∀ p, |P.g p j u - P.g p j t| < η/2 := by
    rw [eventually_all]
    intro j
    let G : C(ℝ × K,ℝ) := ⟨fun z => P.g z.2 j z.1,(hc j).comp continuous_swap⟩
    obtain ⟨δ,hδ,hj⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous
        (G.curry.continuous.continuousOn (s := Icc x y))) _ (half_pos hη)
    filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
    intro t ht u hu hut p
    have he := (ContinuousMap.dist_lt_iff (half_pos hη)).mp
      (hj _ hu _ ht ((Real.dist_eq u t).trans_lt (hut.trans_lt hh.2))) p
    exact (Real.dist_eq _ _).symm.trans_lt he
  filter_upwards [Ioo_mem_nhdsGT (half_pos hη),hall] with h hh h₀
  intro n hn i t ht p
  have hb := interval_subset hh.1 hn i
  rw [averaged,← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt (norm_sum_le _ _)
  apply lt_of_le_of_lt (b := ∑ j, η * ‖D j‖)
  · apply Finset.sum_le_sum
    intro j _
    have hj := end_mem x hh.1 i j
    have ha := h₀ j _ (hb ht) _ (hb hj)
      (abs_sub_le_iff.mpr (by constructor <;> linarith [ht.1,ht.2,hj.1,hj.2])) p
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change |P.g p j _ + h - P.g p j t| ≤ η
    rw [abs_lt] at ha
    rw [abs_le]
    constructor <;> linarith [hh.1,hh.2]
  · rw [← Finset.mul_sum]
    have he : η * (M+1) = ε := div_mul_cancel₀ _ hp.ne'
    change η * M < ε
    linarith

/-- Use half-open intervals to assign each time to a unique slot. -/
def region (x h : ℝ) (i : Fin n) := Ico (x+h*i.val) (x+h*i.val+h)

theorem covered (hh : 0 < h) {t : ℝ} (ht : t ∈ Ico x (x + n*h)) :
    ∃ i : Fin n, t ∈ region x h i ∧ ∀ j, t ∈ region x h j → j = i := by
  let u := (t-x)/h
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht.1) hh.le
  have hn : ⌊u⌋₊ < n := (Nat.floor_lt hu).mpr
    ((div_lt_iff₀ hh).mpr (by linarith [ht.2]))
  refine ⟨⟨⌊u⌋₊,hn⟩,⟨?_,?_⟩,?_⟩
  · have he := (le_div_iff₀ hh).mp (Nat.floor_le hu)
    change x + h * ⌊u⌋₊ ≤ t
    linarith
  · have he := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one u)
    change t < x + h * ⌊u⌋₊ + h
    linarith
  · intro j hj
    refine Fin.ext (le_antisymm (Nat.le_floor ((le_div_iff₀ hh).mpr ?_)) ?_)
    · linarith [hj.1]
    · have he : u < (j.val:ℝ) + 1 := (div_lt_iff₀ hh).mpr (by linarith [hj.2])
      exact Nat.le_of_lt_succ ((Nat.floor_lt hu).mpr (by push_cast; exact he))

def step (ν : Measure ℝ) [IsFiniteMeasure ν] (x h : ℝ) (V : Fin n → X) : Lp X 2 ν :=
  ∑ i, Time.stamp ν (show MeasurableSet (region x h i) from measurableSet_Ico) (V i)

theorem step_ae (x h : ℝ) (V : Fin n → X) (hh : 0 < h) :
    ∀ᵐ t ∂ν, t ∈ Ico x (x + n*h) → ∃ i : Fin n,
      t ∈ interval x h i ∧ step ν x h V t = V i := by
  let v (i : Fin n) := Time.stamp ν
    (show MeasurableSet (region x h i) from measurableSet_Ico) (V i)
  have ha (i : Fin n) := Time.stamp_ae (ν := ν)
    (show MeasurableSet (region x h i) from measurableSet_Ico) (V i)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ v,ae_all_iff.mpr ha] with t hs hv
  intro ht
  obtain ⟨i,hi,hu⟩ := covered hh ht
  refine ⟨i,Ico_subset_Icc_self hi,?_⟩
  change (∑ j, v j) t = V i
  rw [hs,Finset.sum_apply,Finset.sum_eq_single i]
  · exact (hv i).trans (indicator_of_mem hi _)
  · exact fun j _ hj => (hv j).trans (indicator_of_notMem (fun h => hj (hu j h)) _)
  · simp

/-- The step approximation associated to the actual sampled rates. -/
def sampled (ν : Measure ℝ) [IsFiniteMeasure ν] (P : Program K m) (D : Fin m → X)
    (x width : ℝ) (n : ℕ) (p : K) :=
  step ν x (width/n) (fun i : Fin n => (P.data p).averaged D x (width/n) i)

omit [CompactSpace K] in
theorem sampled_continuous (ν : Measure ℝ) [IsFiniteMeasure ν] (P : Program K m)
    (D : Fin m → X) (x width : ℝ) (n : ℕ) :
    Continuous (sampled ν P D x width n) := by
  unfold sampled step
  apply continuous_finsetSum
  intro i _
  apply Continuous.comp (Time.stamp ν
    (show MeasurableSet (region x (width/n) i) from measurableSet_Ico)).continuous
  unfold averaged
  exact continuous_finsetSum _
    (fun j _ => ((P.joint j _).add continuous_const).smul continuous_const)

/-- Convergence in the space-time norm, uniform in the compact parameters. -/
theorem sampled_uniform (P : Program K m) (D : Fin m → X)
    (hc : ∀ j, Continuous (fun z : K × ℝ => P.g z.1 j z.2))
    {V : K → Lp X 2 ν} (hv : ∀ p, ⇑(V p) =ᵐ[ν] fun t => ∑ j, P.g p j t • D j)
    (ht : ∀ᵐ t ∂ν, t ∈ Ioo x (x+width)) (hw : 0 < width) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p, ‖V p - sampled ν P D x width n p‖ < ε := by
  let Z := Time.stamp ν (MeasurableSet.univ : MeasurableSet (univ : Set ℝ)) (1:ℝ)
  let η := ε/(‖Z‖+1)
  have hη : 0 < η := by unfold η; positivity
  have hlim : Tendsto (fun n : ℕ => width/n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_natCast_atTop_atTop.const_div_atTop width,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn using div_pos hw (Nat.cast_pos.mpr hn)
  filter_upwards [hlim.eventually (uniform (x := x) (y := x+width) P D hc hη),
    eventually_gt_atTop 0] with n hn hn'
  intro p
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  have hh := div_pos hw hp
  have he : x + n*(width/n) = x+width := by rw [mul_div_cancel₀ _ hp.ne']
  let W := fun i : Fin n => (P.data p).averaged D x (width/n) i
  have hb : ‖V p - sampled ν P D x width n p‖ ≤ ‖η • Z‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ht,hv p,step_ae (ν := ν) x _ W hh,
      Lp.coeFn_sub (V p) (sampled ν P D x width n p), Lp.coeFn_smul η Z,
      Time.stamp_ae (ν := ν) MeasurableSet.univ (1:ℝ)] with t ht' hv' hs hsub hm hz
    rw [he] at hs
    obtain ⟨i,hi,hi'⟩ := hs (Ioo_subset_Ico_self ht')
    change sampled ν P D x width n p t = W i at hi'
    change Z t = _ at hz
    rw [hsub,Pi.sub_apply,hm,Pi.smul_apply,hz,indicator_of_mem (mem_univ _),
      hv',hi',norm_sub_rev,smul_eq_mul,mul_one,Real.norm_eq_abs,abs_of_pos hη]
    exact (hn n he.le i t hi p).le
  have heη : η * (‖Z‖+1) = ε := div_mul_cancel₀ _ (by positivity)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hη] at hb
  linarith

end Sampling
end SingleControl.Cone
