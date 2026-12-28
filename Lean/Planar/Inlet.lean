module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Arcs
public import Planar.InletDensity
public import Boundary.Program
public import Mathlib.Tactic.LinearCombination

/-!
# The mean-flow step for two independently chosen arcs

The amplitude program for the two inputs uses positive arclength
on the whole inlet. The map y ↦ 1 + y/L changes this to the coordinate in
Boundary.Primitive. This allows the affine program from Boundary.Schedule
to be used with arbitrary smooth positive inlet densities. The entry chart
is a geometric hypothesis, isolated from the control construction.

Adapted from Boundary.Program and Boundary.Primitive (Apache-2.0). The normalization of time in the actual cycle
is handled separately.
-/

@[expose] public section
noncomputable section
namespace Planar.Inlet

open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl
open scoped Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {S : ℝ}

/-- Choice of a common reversal parameter for the two flow directions. -/
theorem reversal_scale {p : Densities c} {q φ : ℝ → ℝ} (hp : Saturates p q φ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ y ∈ ArcControl.region c,
      let R := fun u => q u / Wall.q₀ p.u p.v u
      threshold κ R y ∈ Icc (1/2 : ℝ) (3/2) ∧
        1 + κ * R y ∈ Icc (1/2 : ℝ) (3/2) := by
  obtain ⟨_,_,_,_,_,⟨C,hC⟩,_,_⟩ := hp
  let κ := 1 / (2 * (|C| + 1))
  have hκ : 0 < κ := by unfold κ; positivity
  have hbound : κ * (|C|+1) = 1/2 := by
    have h : 0 < |C| + 1 := by positivity
    unfold κ
    field_simp
  refine ⟨κ,hκ,?_⟩
  intro y hy R
  have h : |κ * R y| ≤ 1/2 := by
    rw [abs_mul, abs_of_pos hκ, ← hbound]
    exact mul_le_mul_of_nonneg_left ((hC y hy).trans (by linarith [le_abs_self C])) hκ.le
  obtain ⟨hl,hr⟩ := abs_le.mp h
  unfold threshold
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- Physical arclength as a function of the normalized label. -/
def arclength (L r : ℝ) : ℝ := L * (r-1)

theorem length_label {L : ℝ} (hL : 0 < L) (y : ℝ) :
    arclength L (Wall.label L y) = y := by
  unfold arclength Wall.label
  field_simp
  ring

theorem length_iff {L r : ℝ} (hL : 0 < L) :
    arclength L r ∈ Ioo 0 L ↔ r ∈ Ioo (1:ℝ) 2 := by
  unfold arclength
  constructor
  · rintro ⟨hl,hr⟩
    constructor
    · by_contra! h
      exact hl.not_ge (mul_nonpos_of_nonneg_of_nonpos hL.le (sub_nonpos.mpr h))
    · by_contra! h
      exact hr.not_ge (by nlinarith [mul_le_mul_of_nonneg_left h hL.le])
  · rintro ⟨hl,hr⟩
    exact ⟨mul_pos hL (sub_pos.mpr hl),
      by nlinarith [mul_lt_mul_of_pos_left hr hL]⟩

def relabel (L : ℝ) : (Plane → ℝ) →ₗ[ℝ] (Plane → ℝ) where
  toFun := fun B x => B (x.1, arclength L x.2)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem relabel_data {L : ℝ} (hL : 0 < L) {B : Plane → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) B) (hs : tsupport B ⊆ Ioo 0 S ×ˢ Ioo 0 L) :
    ContDiff ℝ (⊤ : ℕ∞) (relabel L B) ∧
    tsupport (relabel L B) ⊆ Ioo 0 S ×ˢ Ioo 1 2 := by
  let j := fun x : Plane => (x.1, arclength L x.2)
  have hj : ContDiff ℝ (⊤ : ℕ∞) j :=
    contDiff_fst.prodMk (contDiff_const.mul (contDiff_snd.sub contDiff_const))
  have ht : tsupport (relabel L B) ⊆ j ⁻¹' tsupport B :=
    closure_minimal (fun x hx => subset_tsupport B (show B (j x) ≠ 0 from hx))
      ((isClosed_tsupport B).preimage hj.continuous)
  refine ⟨hb.comp hj,?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := hs (ht hx)
  exact ⟨h₁,(length_iff hL).mp h₂⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Exact inversion of the displacement average for an affine family, with the physical
density kept independent of every target and observation. -/
theorem exact_inlet (p : Densities c) (B : E →ᵃ[ℝ] (Plane → ℝ))
    (hB : ∀ u, ContDiff ℝ (⊤ : ℕ∞) (B u))
    (hs : ∀ u, tsupport (B u) ⊆ Ioo 0 S ×ˢ Ioo 0 c.L) :
    ∃ A : E →ᵃ[ℝ] (Plane → ℝ), (∀ u, Amplitude S (A u)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun z : E × Plane => A z.1 z.2) ∧
      ∀ u s, ∀ y ∈ Ioo 0 c.L,
        effective (1/4) (Wall.label c.L) p.u (A u) s y = B u (s,y) := by
  let f := p.u ∘ arclength c.L
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    p.smooth_u.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hpos : ∀ x ∈ Ioo (1:ℝ) 2, 0 < f x :=
    fun x hx => p.in_pos _ ((length_iff c.pos).mpr hx)
  let D := (relabel c.L).toAffineMap.comp B
  have hd (u : E) : ContDiff ℝ (⊤ : ℕ∞) (D u) :=
    (relabel_data c.pos (hB u) (hs u)).1
  have ht (u : E) : tsupport (D u) ⊆ Ioo 0 S ×ˢ Ioo 1 2 :=
    (relabel_data c.pos (hB u) (hs u)).2
  obtain ⟨A,ha⟩ := pulseSignal_family_affine hf hpos D hd ht
  refine ⟨A,?_,?_,?_⟩
  · intro u
    rw [ha]
    have h := pulseSignal_localized f (ht u)
    have hsub : tsupport (pulseSignal f (D u)) ⊆ Ioo 0 S ×ˢ Ioo 0 3 := by
      intro z hz
      exact ⟨(h hz).1, (Ioo_subset_Ioo (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (3:ℝ)/4 ≤ 3)) (h hz).2⟩
    exact ⟨pulseSignal_smooth hf hpos (hd u) (ht u),
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport _)
        (hsub.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)),hsub⟩
  · simp_rw [ha]
    exact pulseSignal_joint_smooth hf hpos D hd ht
  · intro u s y hy
    have hx : Wall.label c.L y ∈ Ioo (1:ℝ) 2 := Wall.label_range c.pos hy
    have h := pulseSignal_integral hf hpos (hd u) (ht u) s hx
    have hf' : f (Wall.label c.L y) = p.u y := by
      rw [show f = p.u ∘ arclength c.L from rfl, Function.comp_apply, length_label c.pos]
    have hd' : D u (s,Wall.label c.L y) = B u (s,y) := by
      change B u (s,arclength c.L (Wall.label c.L y)) = _
      rw [length_label c.pos]
    rw [hf',hd'] at h
    have he : threshold (1/4) (Wall.label c.L) y = inletThreshold (Wall.label c.L y) := by
      unfold threshold inletThreshold
      ring
    have hp := (p.in_pos _ hy).ne'
    have hr : 0 < inletThreshold (Wall.label c.L y) :=
      lt_trans (by norm_num) (inletThreshold_mem hx).1
    rw [effective,he,ha]
    rw [div_mul_eq_mul_div,div_eq_iff hr.ne']
    apply mul_left_cancel₀ hp
    linear_combination h

/-- Geometric properties of the entrance chart used by the mean-flow argument.
The chart uses actual travel time and physical arclength. -/
abbrev strip (c : Arcs Ω Γ) (Φ : ℝ → Plane → Plane) :=
  Transit.strip Ω (Ioo 0 c.L) Φ c.ξ

structure Entrance (c : Arcs Ω Γ) (Φ : ℝ → Plane → Plane) (S : ℝ) : Prop where
  open_strip : IsOpen (strip c Φ)
  bijective : BijOn (Transit.entrance Φ c.ξ) (strip c Φ) Ω
  regular : ContDiffOn ℝ (⊤ : ℕ∞) (Transit.entrance Φ c.ξ) (strip c Φ)
  nonsingular : ∀ x ∈ strip c Φ, LinearMap.det
    (fderiv ℝ (Transit.entrance Φ c.ξ) x).toLinearMap ≠ 0
  transit : ∀ x ∈ strip c Φ, x.1 < S

variable {Φ : ℝ → Plane → Plane}

/-- Terminal pairing in the entrance chart. This tests the entire strip. -/
def Encodes (p : Densities c) (Φ : ℝ → Plane → Plane) (S : ℝ)
    (a w : Plane → ℝ) : Prop :=
  ∀ z ∈ strip c Φ, effective (1/4) (Wall.label c.L) p.u a (S-z.1) z.2 =
    w (Transit.entrance Φ c.ξ z)

/-- For the two prescribed profiles, solve the inflow equation exactly on affine
families of compactly supported smooth targets. The dependence on each
parameter is affine, and all derivatives are jointly continuous. -/
theorem mean_flow_family (p : Densities c) (h : Entrance c Φ S)
    (W : E →ᵃ[ℝ] (Plane → ℝ)) (hw : ∀ u, ContDiff ℝ (⊤ : ℕ∞) (W u))
    (hk : ∀ u, HasCompactSupport (W u)) (hs : ∀ u, tsupport (W u) ⊆ Ω) :
    ∃ A : E →ᵃ[ℝ] (Plane → ℝ), (∀ u, Amplitude S (A u)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun z : E × Plane => A z.1 z.2) ∧
      ∀ u, Encodes p Φ S (A u) (W u) := by
  let B := (Transit.inflowLinear S Ω (Ioo 0 c.L) Φ c.ξ).toAffineMap.comp W
  have data (u : E) : ContDiff ℝ (⊤ : ℕ∞) (B u) ∧ HasCompactSupport (B u) ∧
      tsupport (B u) ⊆ Ioo 0 S ×ˢ Ioo 0 c.L :=
    Transit.smooth_inflow h.open_strip h.bijective h.regular h.nonsingular h.transit
      (hw u) (hk u) (hs u)
  obtain ⟨A,ha,hc,he⟩ := exact_inlet p B (fun u => (data u).1) (fun u => (data u).2.2)
  refine ⟨A,ha,hc,?_⟩
  intro u z hz
  rw [he u _ z.2 hz.2.1]
  change Transit.inflow S Ω (Ioo 0 c.L) Φ c.ξ (W u) (S-z.1,z.2) = _
  have hdr : Transit.reverseTime S (S-z.1,z.2) = z := by
    simp [Transit.reverseTime]
  rw [Transit.inflow,Function.comp_apply,hdr,indicator_of_mem hz]
  rfl

/-- Terminal vorticities of the steady transport problem with an effective
inlet trace. The representative is specified before quotienting in L². -/
def meanOutputs (p : Densities c) (Φ : ℝ → Plane → Plane) (S : ℝ) :
    Set (Vorticity Ω) :=
  {v | ∃ a w : Plane → ℝ, Amplitude S a ∧ Encodes p Φ S a w ∧
    w =ᵐ[volume.restrict Ω] ⇑v}

theorem test_outputs (p : Densities c) (h : Entrance c Φ S) (u : TestSpace Ω) :
    u.val ∈ meanOutputs p Φ S := by
  obtain ⟨hw,hk,hs,he⟩ := representative_represents u
  let W : ℝ →ᵃ[ℝ] (Plane → ℝ) := AffineMap.const ℝ ℝ (representative Ω u)
  obtain ⟨A,ha,_,hA⟩ :=
    mean_flow_family p h W (fun _ => hw) (fun _ => hk) (fun _ => hs)
  exact ⟨A 0,representative Ω u,ha 0,hA 0,he⟩

/-- For every admissible inlet density, the mean flow yields L² density
of terminal vorticities. This stronger norm uses positivity of the trace
throughout the inlet. It would fail for general full-support traces. -/
theorem mean_outputs_dense (p : Densities c) (h : Entrance c Φ S) (ho : IsOpen Ω) :
    Dense (meanOutputs p Φ S) := by
  refine Dense.mono ?_ (testSpace_dense ho)
  rintro _ ⟨u,rfl⟩
  exact test_outputs p h u

/-- The corresponding reconstructed velocities are dense even in H¹. -/
theorem mean_velocities_dense (p : Densities c) (h : Entrance c Φ S)
    (dom : Domain Ω Γ) (hc : Function.Bijective (curl Ω)) :
    Dense ((reconstruction hc) '' (meanOutputs p Φ S)) := by
  refine Dense.mono ?_ (dense_reconstruction hc _ (testSpace_dense dom.isOpen))
  rintro _ ⟨u,rfl⟩
  exact ⟨u.val,test_outputs p h u,rfl⟩


/-- The profile ratio, including its value on the outlet. -/
def normalRatio (p : Densities c) (q : ℝ → ℝ) (x : ℝ) :=
  q x / Wall.q₀ p.u p.v x

/-- The entry coordinate is chosen before the travel times or the test.
The test F includes the positive Jacobian of the entrance chart. -/
theorem saturation_separates {p : Densities c} {q φ : ℝ → ℝ} (hp : Saturates p q φ) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ y ∈ ArcControl.region c, threshold κ (normalRatio p q) y ∈ Icc (1/2:ℝ) (3/2)) ∧
      ∀ S : ℝ, ∀ F : ℝ → ℝ → ℝ,
        Integrable (fun z : Plane => F z.1 z.2 * φ z.2) (rectangle S c.L) →
        ∀ D : ℝ → Set ℝ,
        (∀ᵐ s ∂volume.restrict (Ioo 0 S),
          IsOpen (D s) ∧ D s ⊆ Ioo 0 c.L ∧ ContinuousOn (F s) (D s)) →
        Annihilates κ S c.L (normalRatio p q) φ F →
        ∀ᵐ s ∂volume.restrict (Ioo 0 S), ∀ y ∈ D s, F s y = 0 := by
  obtain ⟨κ,hk,hb⟩ := reversal_scale hp
  obtain ⟨hq,hφ,_,_,_,_,hr,hs⟩ := hp
  have hm : Measurable (normalRatio p q) :=
    hq.continuous.measurable.div (p.smooth_v.continuous.sub p.smooth_u.continuous).measurable
  refine ⟨κ,hk,fun y hy => (hb y hy).1,?_⟩
  intro S F hi D hd hann
  exact slice_separation hk (fun y hy => (hb y (Or.inl hy)).1)
    hm hr hφ.continuous hs hi D hd hann

/-- The mean-flow control law for the two explicit normal profiles uses
exactly the ratio of their actual traces on the inlet. -/
theorem explicit_ratio (p : Densities c) {y : ℝ} (hy : y ∈ Ioo 0 c.L) :
    normalRatio p (Wall.q₁ c.L p.u p.v) y = Wall.label c.L y := by
  have hv := p.out_off y (fun h => (not_lt.mpr c.gap.le) (h.1.trans hy.2))
  rw [normalRatio,Wall.q₁,Wall.q₀,hv,mul_zero,zero_sub,zero_sub,
    div_eq_iff (neg_ne_zero.mpr (p.in_pos _ hy).ne'),mul_neg]

theorem encoded_physical {p : Densities c} {a w : Plane → ℝ} (he : Encodes p Φ S a w) :
    ∀ z ∈ strip c Φ, effective (1/4) (normalRatio p (Wall.q₁ c.L p.u p.v)) p.u a
      (S-z.1) z.2 = w (Transit.entrance Φ c.ξ z) := by
  intro z hz
  simpa only [effective,threshold,explicit_ratio p hz.2.1] using he z hz

end Planar.Inlet
