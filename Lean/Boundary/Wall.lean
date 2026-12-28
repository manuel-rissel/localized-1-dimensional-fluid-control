module

public import Boundary.Arc

/-!
# Physical profiles on the control arc

A smooth constant-speed parametrization has a local coordinate on the wall.
Extending by zero outside this chart preserves smoothness on the boundary
because the supports lie strictly inside the chart. The reciprocal speed
in the physical profiles cancels the arclength Jacobian in every flux.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Filter MeasureTheory Spatial
open scoped ContDiff Topology

variable {Ω Γ : Set Plane}

namespace Spatial.Chart

omit spatialPair in
theorem defining_zero {ρ : Plane → ℝ} {z : Plane} (hρ : Continuous ρ)
    (hz : z ∈ frontier Ω) (hw : ∀ᶠ x in 𝓝 z, x ∈ Ω ↔ ρ x < 0) : ρ z = 0 := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨x, hx, hsign, hpos⟩ := ((mem_closure_iff_frequently.mp hz.1).and_eventually
      (hw.and (hρ.continuousAt.eventually (lt_mem_nhds h)))).exists
    exact (hsign.mp hx).not_ge hpos.le
  · by_contra! h
    apply hz.2
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hw, hρ.continuousAt.eventually (gt_mem_nhds h)] with x he hl
    exact he.mpr hl

variable (c : Chart Ω Γ)

omit spatialPair in
/-- The local inverse of the chart is the restriction of a smooth function
of the ambient coordinates. First invert the tangential projection of the
curve, then use injectivity of the two-dimensional coordinates. -/
theorem local_coordinate {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 5) :
    ∃ k : Plane → ℝ, ContDiffAt ℝ ∞ k (c.ξ y) ∧ k (c.ξ y) = y ∧
      ∀ᶠ x in 𝓝[frontier Ω] (c.ξ y), k x ∈ Ioo (0:ℝ) 5 ∧ c.ξ (k x) = x := by
  obtain ⟨ρ,hρ,_,hn,hwall,_⟩ := c.normal y hy
  let l := Arc.projection (gradient ρ (c.ξ y))
  let F : Plane → Plane := fun x => (ρ x, l x)
  have hF : ContDiff ℝ ∞ F := hρ.prodMk l.contDiff
  let A := (fderiv ℝ F (c.ξ y)).toContinuousLinearEquivOfDetNeZero
    (Arc.coordinate_invertible hρ hn)
  have hd : HasFDerivAt F (A : Plane →L[ℝ] Plane) (c.ξ y) := by
    rw [show (A : Plane →L[ℝ] Plane) = fderiv ℝ F (c.ξ y) from
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _]
    exact (hF.differentiable (by simp) _).hasFDerivAt
  have hξ := c.smooth.contDiffAt (isOpen_Ioo.mem_nhds hy)
  have hξ' := (hξ.differentiableAt (by simp)).hasDerivAt
  have hξρ : ∀ᶠ t in 𝓝 y, ρ (c.ξ t) = 0 := by
    filter_upwards [isOpen_Ioo.eventually_mem hy,
      hξ.continuousAt.eventually hwall.eventually_nhds] with t ht hw
    exact defining_zero hρ.continuous (c.wall (c.image ht)) hw
  let g := l ∘ c.ξ
  have hg : ContDiffAt ℝ ∞ g y := l.contDiff.contDiffAt.comp y hξ
  have hgr : HasDerivAt g (l (deriv c.ξ y)) y := l.hasFDerivAt.comp_hasDerivAt y hξ'
  have hgr' : l (deriv c.ξ y) ≠ 0 := by
    intro h
    have hf : HasDerivAt (ρ ∘ c.ξ) 0 y :=
      (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq hξρ
    have hp : HasDerivAt (F ∘ c.ξ) (0, l (deriv c.ξ y)) y := hf.prodMk hgr
    have hz : A (deriv c.ξ y) = 0 := by
      change (A : Plane →L[ℝ] Plane) (deriv c.ξ y) = 0
      rw [(hd.comp_hasDerivAt y hξ').unique hp, h]
      rfl
    have hu := A.injective (hz.trans (map_zero A).symm)
    have hs := c.speed y hy
    rw [hu] at hs
    exact (c.rate_pos y).ne (by simpa [vector] using hs)
  have hnz : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have he := hgr.hasFDerivAt_equiv hgr'
  let a := hg.localInverse he hnz
  have ha : ContDiffAt ℝ ∞ a (g y) := hg.to_localInverse he hnz
  have hai : ∀ᶠ s in 𝓝 (g y), g (a s) = s :=
    (hg.hasStrictFDerivAt' he hnz).eventually_right_inverse
  let k := a ∘ l
  have hk : ContDiffAt ℝ ∞ k (c.ξ y) := ha.comp (f := ⇑l) _ l.contDiff.contDiffAt
  have hky : k (c.ξ y) = y := hg.localInverse_apply_image he hnz
  have hkt : Tendsto k (𝓝 (c.ξ y)) (𝓝 y) := by
    simpa only [hky] using hk.continuousAt.tendsto
  have ht := hξ.continuousAt.tendsto.comp hkt
  let b := hF.contDiffAt.localInverse hd hnz
  have hb : ∀ᶠ x in 𝓝 (c.ξ y), b (F x) = x :=
    (hF.contDiffAt.hasStrictFDerivAt' hd hnz).eventually_left_inverse
  have hil : ∀ᶠ x in 𝓝 (c.ξ y), g (k x) = l x := l.continuous.continuousAt.eventually hai
  refine ⟨k,hk,hky,?_⟩
  have him : ∀ᶠ x in 𝓝 (c.ξ y), x ∈ frontier Ω → k x ∈ Ioo (0:ℝ) 5 ∧ c.ξ (k x) = x := by
    filter_upwards [hkt.eventually (isOpen_Ioo.eventually_mem hy), hkt.eventually hξρ,
      hwall.eventually_nhds, hil, hb, ht.eventually hb] with x hx hρk hw hel hbx hbk
    intro hxf
    have hfx : F (c.ξ (k x)) = F x :=
      Prod.ext (hρk.trans (defining_zero hρ.continuous hxf hw).symm) hel
    exact ⟨hx,hbk.symm.trans ((congrArg b hfx).trans hbx)⟩
  filter_upwards [him.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h₁ h₂
  exact h₁ h₂

/-- Convert a normalized pair into physical values and extend by zero.
Smoothness is asserted only along the actual boundary. -/
def wallProfile (P : ℝ → ℝ × ℝ) : Plane → ℝ × ℝ :=
  (c.ξ '' Ioo (0:ℝ) 5).indicator (fun z =>
    let y := Function.invFunOn c.ξ (Ioo 0 5) z
    (c.rate y)⁻¹ • P y)

omit spatialPair in
theorem wallProfile_apply (P : ℝ → ℝ × ℝ) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 5) :
    c.wallProfile P (c.ξ y) = (c.rate y)⁻¹ • P y := by
  rw [wallProfile, indicator_of_mem (mem_image_of_mem _ hy), c.inj.leftInvOn_invFunOn hy]

omit spatialPair in
theorem wallProfile_off (P : ℝ → ℝ × ℝ) {x : Plane} (hx : x ∉ c.ξ '' Ioo (0:ℝ) 5) :
    c.wallProfile P x = 0 := indicator_of_notMem hx _

omit spatialPair in
theorem compact_subarc : IsCompact (c.ξ '' Icc (1:ℝ) 4) :=
  isCompact_Icc.image_of_continuousOn (c.smooth.continuousOn.mono
    (Icc_subset_Ioo (by norm_num) (by norm_num)))

omit spatialPair in
theorem subarc_localized : c.ξ '' Icc (1:ℝ) 4 ⊆ Γ :=
  image_subset_iff.mpr fun _ hy => c.image (Icc_subset_Ioo (by norm_num) (by norm_num) hy)

variable {P : ℝ → ℝ × ℝ}

omit spatialPair in
theorem wallProfile_support (hs : tsupport P ⊆ Icc (1:ℝ) 4) :
    tsupport (c.wallProfile P) ⊆ c.ξ '' Icc (1:ℝ) 4 := by
  apply closure_minimal _ c.compact_subarc.isClosed
  intro x hx
  by_cases h : x ∈ c.ξ '' Ioo (0:ℝ) 5
  · obtain ⟨y,hy,rfl⟩ := h
    apply mem_image_of_mem
    apply hs
    apply subset_tsupport
    intro hz
    apply hx
    rw [c.wallProfile_apply P hy, hz, smul_zero]
  · exact (hx (c.wallProfile_off P h)).elim

omit spatialPair in
theorem wallProfile_smooth (hp : ContDiff ℝ ∞ P) (hs : tsupport P ⊆ Icc (1:ℝ) 4) :
    ContDiffOn ℝ ∞ (c.wallProfile P) (frontier Ω) := by
  intro x hx
  by_cases h : x ∈ c.ξ '' Ioo (0:ℝ) 5
  · obtain ⟨y,hy,rfl⟩ := h
    obtain ⟨k,hk,_,hi⟩ := c.local_coordinate hy
    have hc : ContDiffAt ℝ ∞ (fun z => (c.rate (k z))⁻¹ • P (k z)) (c.ξ y) :=
      ((c.rate_smooth.contDiffAt.comp _ hk).inv (c.rate_pos _).ne').smul
        (hp.contDiffAt.comp _ hk)
    refine hc.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [hi] with z hz
    exact (congrArg (c.wallProfile P) hz.2.symm).trans (c.wallProfile_apply P hz.1)
  · have hout : x ∉ c.ξ '' Icc (1:ℝ) 4 :=
      fun he => h (image_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) he)
    have hev : ∀ᶠ z in 𝓝 x, c.wallProfile P z = 0 := by
      filter_upwards [c.compact_subarc.isClosed.isOpen_compl.eventually_mem hout] with z hz
      exact Function.notMem_support.mp fun hmem =>
        hz (c.wallProfile_support hs (subset_tsupport _ hmem))
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt

omit spatialPair in
/-- The arclength measure of the parametrized arc has density given by the local speed. -/
theorem wallProfile_flux (hs : tsupport P ⊆ Icc (1:ℝ) 4)
    (hf : (∫ y, (P y).1) = 0) :
    (∫ y in Ioo (0:ℝ) 5, c.rate y * (c.wallProfile P (c.ξ y)).1) = 0 := by
  calc
    _ = ∫ y in Ioo (0:ℝ) 5, (P y).1 := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro y hy
      dsimp only
      rw [c.wallProfile_apply P hy, Prod.smul_fst, smul_eq_mul, mul_inv_cancel_left₀ (c.rate_pos y).ne']
    _ = ∫ y, (P y).1 := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hz : P y = 0 := Function.notMem_support.mp fun he =>
        hy (Icc_subset_Ioo (by norm_num) (by norm_num) (hs (subset_tsupport P he)))
      rw [hz]
      rfl
    _ = 0 := hf

/-- The two chart profiles in combination give exactly the prescribed
normal velocity and vorticity used in the weak formulation. -/
theorem wallProfile_trace (a b : ℝ) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 5) :
    a • c.wallProfile GatePair.P₁ (c.ξ y) + b • c.wallProfile GatePair.P₂ (c.ξ y) =
      c.trace a b y := by
  rw [c.wallProfile_apply _ hy,c.wallProfile_apply _ hy,smul_comm a,smul_comm b,
    ← smul_add,trace]

theorem wallProfile_independent :
    LinearIndependent ℝ ![c.wallProfile GatePair.P₁, c.wallProfile GatePair.P₂] := by
  have inj (a b : ℝ) (he : a • c.wallProfile GatePair.P₁ + b • c.wallProfile GatePair.P₂ = 0) :
      a = 0 ∧ b = 0 := by
    apply GatePair.pair_independent
    intro y
    by_cases hy : y ∈ Ioo (0:ℝ) 5
    · have h : a • c.wallProfile GatePair.P₁ (c.ξ y) + b • c.wallProfile GatePair.P₂ (c.ξ y) = 0 :=
        congrFun he _
      rw [c.wallProfile_trace a b hy] at h
      rw [← c.trace_times_speed, h, smul_zero]
    · have hh (P : ℝ → ℝ × ℝ) (hs : tsupport P ⊆ Icc (1:ℝ) 4) : P y = 0 :=
        Function.notMem_support.mp fun he =>
          hy (Icc_subset_Ioo (by norm_num) (by norm_num) (hs (subset_tsupport P he)))
      simp [hh _ GatePair.P₁_localized, hh _ GatePair.P₂_localized]
  rw [linearIndependent_fin2]
  change c.wallProfile GatePair.P₂ ≠ 0 ∧ ∀ a : ℝ, a • c.wallProfile GatePair.P₂ ≠
    c.wallProfile GatePair.P₁
  constructor
  · intro he
    exact one_ne_zero (inj 0 1 (by simp [he])).2
  · intro a he
    exact (show (-1:ℝ) ≠ 0 by norm_num) (inj (-1) a (by rw [he]; simp)).1

/-- Smoothness and compatibility on the physical wall, with support
confined to a compact subarc of Γ. -/
structure WallAdmissible (P : ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (c.wallProfile P) (frontier Ω)
  chart : ∀ y ∈ Ioo (0:ℝ) 5, c.wallProfile P (c.ξ y) = (c.rate y)⁻¹ • P y
  off : ∀ z ∉ c.ξ '' Ioo (0:ℝ) 5, c.wallProfile P z = 0
  subarc : tsupport (c.wallProfile P) ⊆ c.ξ '' Icc (1:ℝ) 4
  compact : HasCompactSupport (c.wallProfile P)
  localized : tsupport (c.wallProfile P) ⊆ Γ
  flux : (∫ y in Ioo (0:ℝ) 5, c.rate y * (c.wallProfile P (c.ξ y)).1) = 0

omit spatialPair in
theorem wallProfile_admissible (hp : ContDiff ℝ ∞ P) (hs : tsupport P ⊆ Icc (1:ℝ) 4)
    (hf : (∫ y, (P y).1) = 0) : c.WallAdmissible P := by
  have hsub := c.wallProfile_support hs
  exact ⟨c.wallProfile_smooth hp hs, fun _ hy => c.wallProfile_apply P hy,
    fun _ hz => c.wallProfile_off P hz, hsub,
    c.compact_subarc.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans c.subarc_localized, c.wallProfile_flux hs hf⟩

structure WallPair : Prop where
  first : c.WallAdmissible GatePair.P₁
  second : c.WallAdmissible GatePair.P₂
  independent : LinearIndependent ℝ ![c.wallProfile GatePair.P₁, c.wallProfile GatePair.P₂]
  trace : ∀ a b, ∀ y ∈ Ioo (0:ℝ) 5,
    a • c.wallProfile GatePair.P₁ (c.ξ y) + b • c.wallProfile GatePair.P₂ (c.ξ y) =
      c.trace a b y

theorem wall_pair : c.WallPair :=
  ⟨c.wallProfile_admissible GatePair.P₁_smooth GatePair.P₁_localized GatePair.P₁_flux,
    c.wallProfile_admissible GatePair.P₂_smooth GatePair.P₂_localized GatePair.P₂_flux,
    c.wallProfile_independent, fun a b _ hy => c.wallProfile_trace a b hy⟩

end Spatial.Chart

/-- Every prescribed control arc admits a pair on the physical wall.
The chart, hence the profiles, is independent of the flow data. -/
theorem Domain.wall_profiles (h : Domain Ω Γ) :
    ∃ c : Chart Ω Γ, c.Uniform ∧ (∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.L • turn (c.n y)) ∧
      c.WallPair := by
  obtain ⟨c,hu,hc⟩ := h.oriented_chart
  exact ⟨c,hu,hc,c.wall_pair⟩

end LocalizedBoundary
