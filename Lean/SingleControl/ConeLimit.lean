module
public import SingleControl.ConeGaussian

/-! # Passing to geometrically separated Gaussian cuts -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Real
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


variable {ν : Measure ℝ} {C : ClosedCone (Space ν)}

/-- Pointwise convergence with a common L² bound suffices for scalar
cone membership. Representatives may depend on the parameter. -/
theorem Contains.dominated {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot] {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (hg : MemLp g 2 ν) (hf : ∀ᶠ i in l, Contains C (f i))
    (ht : ∀ᵐ r ∂ν, Tendsto (fun i => f i r) l (𝓝 (g r)))
    {B : ℝ → ℝ} (hb : Integrable B ν)
    (hd : ∀ᶠ i in l, ∀ᵐ r ∂ν, (f i r - g r)^2 ≤ B r) :
    Contains C g := by
  have hlim : Tendsto (fun i => ∫ r, (f i r - g r)^2 ∂ν) l (𝓝 0) := by
    have hz : (0:ℝ) = ∫ _ : ℝ, (0:ℝ) ∂ν := by simp
    rw [hz]
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hb ?_
    · filter_upwards [hf] with i hi
      obtain ⟨u,_,he⟩ := hi
      have hfi := (Lp.memLp u).aemeasurable.congr he
      exact ((hfi.sub hg.aemeasurable).pow_const 2).aestronglyMeasurable
    · filter_upwards [hd] with i hi
      filter_upwards [hi] with r hr
      rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    · filter_upwards [ht] with r hr
      simpa using (hr.sub (tendsto_const_nhds (x := g r))).pow 2
  refine ⟨hg.toLp g,C.closed.closure_subset ?_,hg.coeFn_toLp⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨i,⟨u,hu,he⟩,hi⟩ := (hf.and (hlim.eventually
    (gt_mem_nhds (sq_pos_of_pos hε)))).exists
  refine ⟨u,hu,?_⟩
  have heq : dist (hg.toLp g) u ^ 2 = ∫ r, (f i r - g r)^2 ∂ν := by
    rw [dist_comm,dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u (hg.toLp g),he,hg.coeFn_toLp] with r h₁ h₂ h₃
    rw [Real.inner_apply,h₁,Pi.sub_apply,h₂,h₃,sq]
  nlinarith


theorem Contains.bounded [IsFiniteMeasure ν] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot] {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (hg : Measurable g) (hf : ∀ᶠ i in l, Contains C (f i))
    (ht : ∀ᵐ r ∂ν, Tendsto (fun i => f i r) l (𝓝 (g r)))
    {B : ℝ} (hb : ∀ᵐ r ∂ν, |g r| ≤ B)
    (hd : ∀ᶠ i in l, ∀ᵐ r ∂ν, |f i r| ≤ B) :
    Contains C g := by
  refine Contains.dominated (MemLp.of_bound hg.aestronglyMeasurable B hb)
    hf ht (integrable_const ((B+B)^2)) ?_
  filter_upwards [hd] with i hi
  filter_upwards [hi,hb] with r hi' hb'
  exact sq_le_sq' (by linarith [(abs_le.mp hi').1,(abs_le.mp hb').2])
    (by linarith [(abs_le.mp hi').2,(abs_le.mp hb').1])

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {q w : α → ℝ} {R : ℝ}

/-- Analytic strip input at positive time ratios. Here ρ² is the ratio
of successive cut times, including the terminal time 1/2. -/
def GeometricCuts (μ : Measure α) (q w : α → ℝ) : Prop :=
  ∀ n k : ℕ, k ≤ n → ∀ᶠ ρ in 𝓝[>] (0:ℝ), Trace (boundary μ q w) q w
    (fun r => -(max r 0) * payoff ρ r (cuts n k))

theorem GeometricCuts.positive (hw : Measurable w) (hw₂ : MemLp w 2 μ) (hq : Measurable q)
    (hR : 0 ≤ R) (hb : ∀ᵐ x ∂μ, |q x| ≤ R) (h : GeometricCuts μ q w) :
    PositiveCuts μ q w normal := by
  have : IsFiniteMeasure (weighted μ q w) := finite_weighted q hw₂
  intro n k hk
  let es := cuts n k
  let f := fun ρ r : ℝ => -(max r 0) * payoff ρ r es
  let B := R * (mass₁ + es.length * mass₁)
  have hm (ρ : ℝ) : Measurable (f ρ) :=
    (measurable_id.max measurable_const).neg.mul (payoff_measurable ρ es)
  have hbound (ρ : ℝ) (hρ : |ρ| ≤ 1) : ∀ᵐ r ∂weighted μ q w, |f ρ r| ≤ B := by
    filter_upwards [weighted_bound hw hq hb] with r hr
    dsimp [f]
    rw [abs_mul,abs_neg,abs_of_nonneg (le_max_right _ _)]
    exact mul_le_mul (max_le ((le_abs_self r).trans hr) hR)
      (payoff_bound hρ r es) (abs_nonneg _) hR
  let D := (boundary μ q w).preimage (pull μ hw hq).toContinuousLinearMap
  have hf : ∀ᶠ ρ in 𝓝[>] (0:ℝ), Contains D (f ρ) := by
    filter_upwards [h n k hk] with ρ hρ
    exact (trace_iff hw hq (hm ρ)).mp hρ
  have hC : Contains D (f 0) := by
    refine Contains.bounded (hm 0) hf ?_ (hbound 0 (by norm_num)) ?_
    · exact Eventually.of_forall fun r =>
        tendsto_const_nhds.mul ((payoff_limit r es).mono_left nhdsWithin_le_nhds)
    · have hh : ∀ᶠ ρ : ℝ in 𝓝 0, |ρ| < 1 :=
        tendsto_id.abs.eventually (gt_mem_nhds (by simp))
      filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with ρ hρ
      exact hbound _ hρ.le
  have hm' (Φ : ℝ → I) (hc : Continuous Φ) :
      Measurable (fun r => -(max r 0) * (Φ r : ℝ)^k * (1 - (Φ r : ℝ))^(n-k)) := by
    fun_prop
  apply (trace_iff hw hq (hm' normal normal_continuous)).mpr
  refine (hC.scale (inv_nonneg.mpr gain_pos.le)).congr (Eventually.of_forall fun r => ?_)
  dsimp [f,es]
  rw [payoff_independent]
  field_simp [gain_pos.ne']


/-- Both boundary rays, conditional only on realizing the geometrically
spaced Gaussian convolutions by pulse limits. -/
theorem ray_of_geometric (hw : Measurable w) (hw₂ : MemLp w 2 μ) (hq : Measurable q)
    (hR : 0 ≤ R) (hb : ∀ᵐ x ∂μ, |q x| ≤ R)
    (hp : GeometricCuts μ q w) (hn : GeometricCuts μ (-q) w)
    {s : ℝ} (hs : |s| = 1) (F : ℝ → ℝ) (hc : Continuous F) (hf : ∀ x, 0 ≤ F x)
    (hsupp : tsupport F ⊆ Ioi 0) :
    Trace (boundary μ q w) q w (fun r => -s * F (s*r)) :=
  ray_of_cuts hw hw₂ hq hR hb normal_continuous normal_strictMono
    (hp.positive hw hw₂ hq hR hb)
    (hn.positive hw hw₂ hq.neg hR (by simpa using hb)) hs F hc hf hsupp

/-- Exact boundary cone under the same positive-time input. -/
theorem exact_of_geometric (hw : Measurable w) (hw₂ : MemLp w 2 μ) (hq : Measurable q)
    (hR : 0 ≤ R) (hb : ∀ᵐ x ∂μ, |q x| ≤ R)
    (hp : GeometricCuts μ q w) (hn : GeometricCuts μ (-q) w) :
    (boundary μ q w).carrier =
      (pull μ hw hq) '' {H : Space (weighted μ q w) |
        ∀ᵐ r ∂weighted μ q w, r * H r ≤ 0 ∧ (r = 0 → H r = 0)} :=
  exact_of_cuts hw hw₂ hq hR hb normal_continuous normal_strictMono
    (hp.positive hw hw₂ hq hR hb)
    (hn.positive hw hw₂ hq.neg hR (by simpa using hb))

end SingleControl.Cone
