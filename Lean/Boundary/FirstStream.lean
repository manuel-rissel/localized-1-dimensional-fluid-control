module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.SwitchedStreams
public import Boundary.Wall
public import FlowAnalysis.PhysicalStress
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A smooth stream with a prescribed wall flux

Integrating the flux along the oriented arc gives the trace of the
stream with the opposite sign. The zero mean makes this trace zero at
both ends. Local inverse functions and a partition of unity give a
smooth extension to the plane, zero near the rest of the wall.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary.Spatial.Chart
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold

variable {Ω Γ : Set Plane} (c : Chart Ω Γ)

omit spatialPair in
/-- A smooth coordinate on a neighbourhood of each point of the arc.
The initial local coordinate need only be differentiable at the point. -/
theorem coordinate_near {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 5) :
    ∃ a : Plane → ℝ, ∀ᶠ x in 𝓝 (c.ξ y), ContDiffAt ℝ ∞ a x ∧
      (x ∈ frontier Ω → a x ∈ Ioo (0:ℝ) 5 ∧ c.ξ (a x) = x) := by
  obtain ⟨k,hk,hky,hi⟩ := c.local_coordinate hy
  rw [eventually_nhdsWithin_iff] at hi
  let l := fderiv ℝ k (c.ξ y)
  let g := l ∘ c.ξ
  have hg : ContDiffOn ℝ ∞ g (Ioo 0 5) := l.contDiff.comp_contDiffOn c.smooth
  have hξ := c.smooth.contDiffAt (isOpen_Ioo.mem_nhds hy)
  have he : k ∘ c.ξ =ᶠ[𝓝 y] id := by
    filter_upwards [isOpen_Ioo.eventually_mem hy, hξ.continuousAt.eventually hi] with t ht h
    obtain ⟨h₁,h₂⟩ := h (c.wall (c.image ht))
    exact c.inj h₁ ht h₂
  have hξ' := (hξ.differentiableAt (by simp)).hasDerivAt
  have hd : HasDerivAt g 1 y := by
    have h := (hk.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y hξ'
    exact (l.hasFDerivAt.comp_hasDerivAt y hξ').congr_deriv
      (h.unique ((hasDerivAt_id' y).congr_of_eventuallyEq he))
  have hsm := hg.contDiffAt (isOpen_Ioo.mem_nhds hy)
  have hfd := hd.hasFDerivAt_equiv one_ne_zero
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hsm.toOpenPartialHomeomorph g hfd hn
  have hs : y ∈ e.source := hsm.mem_toOpenPartialHomeomorph_source hfd hn
  have ht : g y ∈ e.target := hsm.image_mem_toOpenPartialHomeomorph_target hfd hn
  have hk' : Tendsto k (𝓝 (c.ξ y)) (𝓝 y) := by
    simpa only [hky] using hk.continuousAt.tendsto
  have hg' := (hg.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).continuousAt
    (isOpen_Ioo.mem_nhds hy)
  have hu : ∀ᶠ u in 𝓝 (g y), ContDiffAt ℝ ∞ e.symm u := by
    have ha : Tendsto e.symm (𝓝 (g y)) (𝓝 y) := by
      have h := (e.continuousAt_symm ht).tendsto
      rwa [show e.symm (g y) = y from e.left_inv hs] at h
    filter_upwards [e.open_target.eventually_mem ht, ha.eventually (isOpen_Ioo.eventually_mem hy),
      ha.eventually (hg'.eventually_ne (hd.deriv ▸ one_ne_zero))] with u hu hu' hd'
    have hx := hg.contDiffAt (isOpen_Ioo.mem_nhds hu')
    exact e.contDiffAt_symm_deriv hd' hu (hx.differentiableAt (by simp)).hasDerivAt hx
  refine ⟨e.symm ∘ l, ?_⟩
  filter_upwards [l.continuous.continuousAt.eventually hu,hi,
    hk'.eventually (e.open_source.eventually_mem hs)] with x hx h hx'
  refine ⟨hx.comp _ l.contDiff.contDiffAt, fun hm => ?_⟩
  obtain ⟨ha,hb⟩ := h hm
  have heq : (e.symm ∘ l) x = k x := by
    have he : e (k x) = l x := congrArg l hb
    exact (congrArg e.symm he.symm).trans (e.left_inv hx')
  rw [heq]
  exact ⟨ha,hb⟩

omit spatialPair in
/-- Extend any smooth scalar trace with support on the compact subarc. -/
theorem extend_trace {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hs : ∀ y ∉ Icc (1:ℝ) 4, p y = 0) :
    ∃ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ y ∈ Ioo (0:ℝ) 5, ψ (c.ξ y) = p y) ∧
      ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo (0:ℝ) 5 → ∀ᶠ z in 𝓝 x, ψ z = 0 := by
  classical
  let I := c.ξ '' Ioo (0:ℝ) 5
  let K := c.ξ '' Icc (1:ℝ) 4
  let f : Plane → ℝ := I.indicator (fun z => p (Function.invFunOn c.ξ (Ioo 0 5) z))
  have he (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 5) : f (c.ξ y) = p y := by
    unfold f
    rw [indicator_of_mem (show c.ξ y ∈ I from mem_image_of_mem _ hy),
      c.inj.leftInvOn_invFunOn hy]
  have hzero (z : Plane) (hz : z ∉ K) : f z = 0 := by
    by_cases h : z ∈ I
    · obtain ⟨y,hy,rfl⟩ := h
      exact (he y hy).trans (hs y (fun hh => hz (mem_image_of_mem c.ξ hh)))
    · exact indicator_of_notMem h _
  let T : Plane → Set ℝ := fun x => {v | x ∈ frontier Ω → v = f x}
  have hconvex (x : Plane) : Convex ℝ (T x) := (convex_singleton (f x)).setOfPred_const_imp
  have hK : IsClosed K := c.compact_subarc.isClosed
  have hKI : K ⊆ I := image_mono (Icc_subset_Ioo (by norm_num) (by norm_num))
  have hloc (x : Plane) : ∃ U ∈ 𝓝 x, ∃ g : Plane → ℝ, ContDiffOn ℝ ∞ g U ∧
      ∀ z ∈ U, g z ∈ T z := by
    by_cases h : x ∈ I
    · obtain ⟨y,hy,rfl⟩ := h
      obtain ⟨a,ha⟩ := c.coordinate_near hy
      obtain ⟨U,hU,hu⟩ := eventually_iff_exists_mem.mp ha
      refine ⟨U,hU,p ∘ a,fun z hz => (hp.contDiffAt.comp z (hu z hz).1).contDiffWithinAt,?_⟩
      intro z hz hwall
      obtain ⟨hi,hi'⟩ := (hu z hz).2 hwall
      exact (he _ hi).symm.trans (congrArg f hi')
    exact ⟨Kᶜ, hK.isOpen_compl.mem_nhds (mt (@hKI x) h),fun _ => 0,contDiffOn_const,
      fun z hz _ => (hzero z hz).symm⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, Plane)
    (n := ⊤) hconvex (fun x => by
      obtain ⟨U,hU,g,hs,hm⟩ := hloc x
      exact ⟨U,hU,g,contMDiffOn_iff_contDiffOn.mpr hs,hm⟩)
  have hc : IsClosed (frontier Ω \ I) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    by_cases h : x ∈ frontier Ω
    · have hI : x ∈ I := by_contra (fun hi : x ∉ I => hx ⟨h,hi⟩)
      obtain ⟨y,hy,rfl⟩ := hI
      obtain ⟨k,_,_,hi⟩ := c.local_coordinate hy
      filter_upwards [eventually_nhdsWithin_iff.mp hi] with z hz
      exact fun hm => hm.2 ⟨_,(hz hm.1).1,(hz hm.1).2⟩
    filter_upwards [isClosed_frontier.isOpen_compl.eventually_mem h] with z hz
    exact fun hm => hz hm.1
  obtain ⟨b,hb,hb',_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, Plane)
    (n := ⊤) hc hK (disjoint_left.mpr fun _ hx hy => hx.2 (hKI hy))
  refine ⟨fun z => b z * g z, (contMDiff_iff_contDiff.mp b.contMDiff).mul
    (contMDiff_iff_contDiff.mp g.contMDiff), ?_, ?_⟩
  · intro y hy
    change b (c.ξ y) * g (c.ξ y) = _
    rw [show g (c.ξ y) = f (c.ξ y) from hg _ (c.wall (c.image hy)), he y hy]
    by_cases h : y ∈ Icc (1:ℝ) 4
    · have he' : b (c.ξ y) = 1 :=
        (hb'.filter_mono (nhds_le_nhdsSet (mem_image_of_mem c.ξ h))).self_of_nhds
      rw [he',one_mul]
    rw [hs y h,mul_zero]
  intro x hx h
  filter_upwards [mem_nhdsSet_iff_forall.mp hb _ ⟨hx,h⟩] with z hz
  rw [hz,zero_mul]

omit spatialPair in
/-- A smooth zero-mean density has a smooth primitive vanishing
on both sides of the support. The sign is the stream convention. -/
theorem smooth_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ y ∉ Icc (1:ℝ) 4, f y = 0) (hflux : (∫ y, f y) = 0) :
    ContDiff ℝ ∞ (fun t => -(∫ y in (0:ℝ)..t, f y)) ∧
    (∀ t ∉ Icc (1:ℝ) 4, -(∫ y in (0:ℝ)..t, f y) = 0) ∧
    ∀ t, HasDerivAt (fun r => -(∫ y in (0:ℝ)..r, f y)) (-f t) t := by
  let p (t : ℝ) := -(∫ y in (0:ℝ)..t, f y)
  have hd (t : ℝ) : HasDerivAt p (-f t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 t)
      hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt).neg
  have hP : ContDiff ℝ ∞ p := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩
    rw [show deriv p = -f from funext fun t => (hd t).deriv]
    exact hf.neg
  have ho (t : ℝ) (ht' : t ∉ Icc (1:ℝ) 4) : p t = 0 := by
    unfold p
    by_cases h : t < 1
    · have he : (∫ y in (0:ℝ)..t, f y) = ∫ y in (0:ℝ)..t, (0:ℝ) := by
        refine intervalIntegral.integral_congr (fun y hy => hf0 y ?_)
        exact fun h' => (not_lt.mpr h'.1) (hy.2.trans_lt (max_lt (by norm_num) h))
      simp [he]
    have ht'' := lt_of_not_ge fun h' => ht' ⟨le_of_not_gt h,h'⟩
    rw [intervalIntegral.integral_of_le (by linarith : (0:ℝ) ≤ t),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y (hy : y ∉ Ioc 0 t) =>
        hf0 y (fun hh => hy ⟨by linarith [hh.1],by linarith [hh.2]⟩))]
    exact neg_eq_zero.mpr hflux
  exact ⟨hP,ho,hd⟩

omit spatialPair in
/-- Prescribe normal velocity on the chart and kill the field entirely
near the remaining wall. -/
theorem profile_stream {P : ℝ → ℝ × ℝ}
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (hp : ContDiff ℝ ∞ P) (hs : tsupport P ⊆ Icc (1:ℝ) 4)
    (hflux : (∫ y, (P y).1) = 0) :
    ∃ s : Switched.Stream, (∀ y ∈ Ioo (0:ℝ) 5, Transit.dot (c.n y 0,c.n y 1)
      (Extension.field s.ψ (c.ξ y)) = (P y).1 / c.rate y) ∧
      ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo (0:ℝ) 5 → Extension.field s.ψ x = 0 := by
  let f : ℝ → ℝ := fun y => (P y).1
  have hf0 (y : ℝ) (hy : y ∉ Icc (1:ℝ) 4) : f y = 0 := by
    have hz : P y = 0 := Function.notMem_support.mp fun h => hy (hs (subset_tsupport P h))
    simp [f,hz]
  obtain ⟨hP,ho,hd⟩ := smooth_primitive hp.fst hf0 hflux
  obtain ⟨ψ,hψ,he,hoff⟩ := c.extend_trace hP ho
  refine ⟨⟨ψ,hψ⟩,?_,?_⟩
  · intro y hy
    have hd' : HasDerivAt (ψ ∘ c.ξ) (-f y) y := (hd y).congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem hy).mono (fun t h => he t h))
    have hξ := ((c.smooth.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt
      (by simp)).hasDerivAt
    have hh := ((hψ.differentiable (by simp) (c.ξ y)).hasFDerivAt.comp_hasDerivAt y hξ).unique hd'
    have h₀ := congrArg (fun v : Vec => v 0) (ht y hy)
    have h₁ := congrArg (fun v : Vec => v 1) (ht y hy)
    simp [vector] at h₀ h₁
    rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates,h₀,h₁] at hh
    simp only [smul_eq_mul] at hh
    change Transit.dot (c.n y 0,c.n y 1) (Extension.field ψ (c.ξ y)) = f y / c.rate y
    apply (eq_div_iff (c.rate_pos y).ne').mpr
    simp [Transit.dot,Extension.field]
    linarith
  intro x hx h
  have hz : ψ =ᶠ[𝓝 x] fun _ => 0 := hoff x hx h
  change Extension.field ψ x = 0
  simp [Extension.field,hz.fderiv_eq]

/-- The first switched pulse, including the endpoint of the inlet. -/
theorem first_stream
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y)) :
    ∃ first : Switched.Stream, ∀ y ∈ Ioc (1:ℝ) 2, Transit.dot (c.n y 0,c.n y 1)
      (Extension.field first.ψ (c.ξ y)) = -inlet c y := by
  obtain ⟨s,h,_⟩ := c.profile_stream ht GatePair.P₁_smooth GatePair.P₁_localized GatePair.P₁_flux
  refine ⟨s, fun y hy => ?_⟩
  have hy0 : y ∈ Ioo (0:ℝ) 5 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hg := GatePair.g_off y (by intro h; linarith [h.1,hy.2])
  rw [h _ hy0]
  simp [GatePair.P₁,hg,inlet,c.rate_inlet y ⟨hy.1.le,hy.2⟩,neg_div]

end LocalizedBoundary.Spatial.Chart
