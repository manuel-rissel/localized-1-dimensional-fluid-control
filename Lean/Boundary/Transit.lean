module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Coordinates for entry and exit along the flow

We start after the nonvanishing argument, with a given smooth flow and
stream function. The potential estimate gives a bound on the time spent
inside. Stream conservation and transversality identify the first contacts.
We derive the entrance chart, its Jacobian under area preservation, the
smoothness of the exit time and the compactly supported incoming trace.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
namespace Transit

open Set Filter

abbrev Plane := ℝ × ℝ

/-- The differential of a scalar potential with Euclidean gradient `v`. -/
def dot (v : Plane) : Plane →L[ℝ] ℝ :=
  v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Euclidean speed squared, independently of the product norm on the chart. -/
def speedSq (v : Plane) : ℝ := v.1 ^ 2 + v.2 ^ 2

/-- The positively oriented tangent when the argument is the outward unit normal. -/
def turn (v : Plane) : Plane := (-v.2, v.1)

variable {K : Set Plane} {Z : Plane → Plane} {H ψ : Plane → ℝ}
    {γ : ℝ → Plane} {a b : ℝ}

/-- The potential along an integral curve has derivative equal to the squared speed. -/
theorem along_potential {s : ℝ}
    (hH : HasFDerivAt H (dot (Z (γ s))) (γ s))
    (hγ : HasDerivAt γ (Z (γ s)) s) :
    HasDerivAt (H ∘ γ) (speedSq (Z (γ s))) s := by
  refine (hH.comp_hasDerivAt s hγ).congr_deriv ?_
  simp [speedSq, dot, pow_two]

/-- The stream function is constant along the same integral curve. -/
theorem stream_conserved (hab : a ≤ b)
    (hψ : ∀ x ∈ K, HasFDerivAt ψ (dot (-turn (Z x))) x)
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (Z (γ t)) t)
    (hK : MapsTo γ (Icc a b) K) :
    ψ (γ b) = ψ (γ a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  have hd : ∀ t ∈ Icc a b, HasDerivAt (ψ ∘ γ) 0 t := by
    intro t ht
    apply ((hψ _ (hK ht)).comp_hasDerivAt t (hγ t ht)).congr_deriv
    simp [dot, turn]
    ring
  obtain ⟨s, _, hs⟩ := exists_hasDerivAt_eq_slope (ψ ∘ γ) (fun _ => 0) hlt
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hs.symm).resolve_right (sub_pos.mpr hlt).ne')

/-- Transit time is bounded by the oscillation of the potential divided by
the lower bound for the squared speed. The interval may touch the wall. -/
theorem transit_bound {lo hi m : ℝ} (hm : 0 < m) (hab : a ≤ b)
    (hH : ∀ x ∈ K, HasFDerivAt H (dot (Z x)) x)
    (hrange : ∀ x ∈ K, H x ∈ Icc lo hi)
    (hmin : ∀ x ∈ K, m ≤ speedSq (Z x))
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (Z (γ t)) t)
    (hK : MapsTo γ (Icc a b) K) :
    b - a ≤ (hi - lo) / m := by
  have hlo := (hrange _ (hK (left_mem_Icc.mpr hab))).1
  have hhi := (hrange _ (hK (right_mem_Icc.mpr hab))).2
  apply (le_div_iff₀ hm).mpr
  rcases hab.eq_or_lt with rfl | hlt
  · rw [sub_self, zero_mul]
    exact sub_nonneg.mpr (hlo.trans hhi)
  have hd : ∀ t ∈ Icc a b, HasDerivAt (H ∘ γ) (speedSq (Z (γ t))) t :=
    fun t ht => along_potential (hH _ (hK ht)) (hγ t ht)
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (H ∘ γ)
    (fun t => speedSq (Z (γ t))) hlt
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have h := hmin _ (hK (Ioo_subset_Icc_self hs))
  rw [he, le_div_iff₀ (sub_pos.mpr hlt), mul_comm] at h
  exact h.trans (sub_le_sub hhi hlo)

/-- Non-vanishing on the compact closure implies a uniform bound for all
passage times, regardless of the trajectory's starting point. -/
theorem uniform_transit_bound (hK : IsCompact K) (hne : K.Nonempty)
    (hH : ∀ x ∈ K, HasFDerivAt H (dot (Z x)) x)
    (hZ : ContinuousOn Z K) (hzero : ∀ x ∈ K, Z x ≠ 0) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ {a b : ℝ} {γ : ℝ → Plane}, a ≤ b →
      (∀ t ∈ Icc a b, HasDerivAt γ (Z (γ t)) t) →
      MapsTo γ (Icc a b) K → b - a ≤ T := by
  have hc : ContinuousOn H K := fun x hx => (hH x hx).continuousAt.continuousWithinAt
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hc
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hne hc
  have hv : ContinuousOn (fun x => speedSq (Z x)) K :=
    (hZ.fst.pow 2).add (hZ.snd.pow 2)
  obtain ⟨m, hm, hspeed⟩ := hK.exists_forall_le' hv (a := 0) (by
    intro x hx
    have hn := hzero x hx
    change 0 < (Z x).1 ^ 2 + (Z x).2 ^ 2
    by_cases h : (Z x).1 = 0
    · have h' : (Z x).2 ≠ 0 := fun he => hn (Prod.ext h he)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h')
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _))
  refine ⟨(H q - H p) / m, div_nonneg (sub_nonneg.mpr (hmin hq)) hm.le, ?_⟩
  intro a b γ hab hγ hγK
  exact transit_bound hm hab hH (fun x hx => ⟨hmin hx, hmax hx⟩) hspeed hγ hγK

/-- Signed area of the parallelogram spanned by two column vectors. -/
def area (u v : Plane) : ℝ := u.1 * v.2 - v.1 * u.2

theorem det_columns (A : Plane →L[ℝ] Plane) :
    LinearMap.det A.toLinearMap = area (A (1, 0)) (A (0, 1)) := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr, area]

theorem area_image (A : Plane →L[ℝ] Plane) (u v : Plane) :
    area (A u) (A v) = LinearMap.det A.toLinearMap * area u v := by
  have expand (w : Plane) : A w = w.1 • A (1, 0) + w.2 • A (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [det_columns, expand u, expand v]
  simp [area]
  ring

/-- The entrance map uses elapsed travel time and inlet arclength. -/
def entrance (Φ : ℝ → Plane → Plane) (ξ : ℝ → Plane) (u : Plane) : Plane :=
  Φ u.1 (ξ u.2)

/-- For an autonomous, area-preserving flow, the absolute Jacobian of
the entrance map is the inward speed. The time column is obtained by
differentiating the flow law at zero, so no variational identity for
the velocity is assumed. -/
theorem entrance_jacobian {t y h : ℝ} {n v : Plane}
    {Φ : ℝ → Plane → Plane} {ξ : ℝ → Plane}
    (hsmooth : DifferentiableAt ℝ (fun u : ℝ × Plane => Φ u.1 u.2) (t, ξ y))
    (hzero : Φ 0 (ξ y) = ξ y)
    (hflow : ∀ s, Φ (t + s) (ξ y) = Φ t (Φ s (ξ y)))
    (hvelocity : HasDerivAt (fun s => Φ s (ξ y)) v 0)
    (harea : LinearMap.det (fderiv ℝ (Φ t) (ξ y)).toLinearMap = 1)
    (hξ : HasDerivAt ξ (turn n) y)
    (hin : dot n v = -h) (hh : 0 ≤ h) :
    |LinearMap.det (fderiv ℝ (entrance Φ ξ) (t, y)).toLinearMap| = h := by
  have hst : DifferentiableAt ℝ (fun u : Plane => (u.1, ξ u.2)) (t, y) :=
    differentiableAt_fst.prodMk (hξ.differentiableAt.comp (t,y) differentiableAt_snd)
  have he : DifferentiableAt ℝ (entrance Φ ξ) (t,y) :=
    DifferentiableAt.comp (g := fun u : ℝ × Plane => Φ u.1 u.2) (t,y) hsmooth hst
  have hsp : DifferentiableAt ℝ (Φ t) (ξ y) :=
    DifferentiableAt.comp (g := fun u : ℝ × Plane => Φ u.1 u.2)
      (f := fun z : Plane => (t,z)) (ξ y) hsmooth
      ((differentiableAt_const t).prodMk differentiableAt_id)
  let A := fderiv ℝ (Φ t) (ξ y)
  let B := fderiv ℝ (entrance Φ ξ) (t,y)
  have first : B (1,0) = A v := by
    have h₁ := he.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (((hasDerivAt_id' (0:ℝ)).const_add t).prodMk (hasDerivAt_const 0 y))
      (by simp)
    have h₂ := hsp.hasFDerivAt.comp_hasDerivAt_of_eq 0 hvelocity hzero.symm
    apply h₁.unique
    exact h₂.congr_of_eventuallyEq (Eventually.of_forall hflow)
  have second : B (0,1) = A (turn n) := by
    have h₁ := he.hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y t).prodMk (hasDerivAt_id' y))
    exact h₁.unique (hsp.hasFDerivAt.comp_hasDerivAt y hξ)
  have hnormal : area v (turn n) = -h := by
    rw [← hin]
    simp [area, turn, dot]
    ring
  change |LinearMap.det B.toLinearMap| = h
  rw [det_columns, first, second, area_image, hnormal]
  change LinearMap.det A.toLinearMap = 1 at harea
  rw [harea, one_mul, abs_neg, abs_of_nonneg hh]


variable {Ω : Set Plane} {I : Set ℝ} {Φ : ℝ → Plane → Plane} {ξ : ℝ → Plane}

/-- Only the first interior passage from an inlet point counts, even if
the extended flow later returns to the domain. -/
def strip (Ω : Set Plane) (I : Set ℝ) (Φ : ℝ → Plane → Plane)
    (ξ : ℝ → Plane) : Set Plane :=
  {u | 0 < u.1 ∧ u.2 ∈ I ∧ ∀ s ∈ Ioc 0 u.1, Φ s (ξ u.2) ∈ Ω}

theorem entrance_injOn (hid : ∀ z, Φ 0 z = z)
    (hadd : ∀ s t z, Φ (s + t) z = Φ s (Φ t z))
    (hξ : InjOn ξ I) (hwall : ∀ y ∈ I, ξ y ∉ Ω) :
    InjOn (entrance Φ ξ) (strip Ω I Φ ξ) := by
  have hinj (s : ℝ) : Function.Injective (Φ s) := by
    intro z w e
    simpa only [← hadd, neg_add_cancel, hid] using congrArg (Φ (-s)) e
  have hshort (u : Plane) (hu : u ∈ strip Ω I Φ ξ)
      (v : Plane) (hv : v ∈ strip Ω I Φ ξ) (e : entrance Φ ξ u = entrance Φ ξ v) :
      v.1 ≤ u.1 := by
    by_contra! h
    have e' : ξ u.2 = Φ (v.1 - u.1) (ξ v.2) := by
      apply hinj u.1
      rw [← hadd, add_sub_cancel]
      exact e
    exact hwall _ hu.2.1 (e'.symm ▸ hv.2.2 _ ⟨sub_pos.mpr h, sub_le_self _ hu.1.le⟩)
  intro u hu v hv e
  have he := le_antisymm (hshort v hv u hu e.symm) (hshort u hu v hv e)
  unfold entrance at e
  rw [he] at e
  exact Prod.ext he (hξ hu.2.1 hv.2.1 (hinj _ e))

/-- Backward travel from any interior point has a first contact with
the wall. The proof uses the potential estimate, then minimizes the
elapsed time over a compact set of exterior points. -/
theorem first_entrance (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω))
    (hH : ∀ x ∈ closure Ω, HasFDerivAt H (dot (Z x)) x)
    (hZ : ContinuousOn Z (closure Ω)) (hzero : ∀ x ∈ closure Ω, Z x ≠ 0)
    (hid : ∀ z, Φ 0 z = z) (hadd : ∀ s t z, Φ (s + t) z = Φ s (Φ t z))
    (hcurve : ∀ z t, HasDerivAt (fun r => Φ r z) (Z (Φ t z)) t)
    {x : Plane} (hx : x ∈ Ω) :
    ∃ a : ℝ, 0 < a ∧ Φ (-a) x ∈ frontier Ω ∧
      ∀ s ∈ Ioc 0 a, Φ s (Φ (-a) x) ∈ Ω := by
  have hc (z : Plane) : Continuous (fun t => Φ t z) :=
    continuous_iff_continuousAt.mpr (fun t => (hcurve z t).continuousAt)
  obtain ⟨T, hT, hbound⟩ := uniform_transit_bound hK ⟨x, subset_closure hx⟩ hH hZ hzero
  let bad := Icc (0:ℝ) (T+1) ∩ (fun s => Φ (-s) x) ⁻¹' Ωᶜ
  have hcompact : IsCompact bad := isCompact_Icc.inter_right
    (hΩ.isClosed_compl.preimage ((hc x).comp continuous_neg))
  have hne : bad.Nonempty := by
    by_contra hn
    have hstay : MapsTo (fun t => Φ t x) (Icc (-(T+1)) 0) (closure Ω) := by
      intro t ht
      apply subset_closure
      by_contra he
      exact hn ⟨-t, ⟨neg_nonneg.mpr ht.2, neg_le.mp ht.1⟩, by simpa using he⟩
    have := hbound (by linarith) (fun t _ => hcurve x t) hstay
    linarith
  obtain ⟨a, ha, hmin⟩ := hcompact.exists_isMinOn hne continuousOn_id
  have he : Φ (-a) x ∉ Ω := ha.2
  have hpos : 0 < a := ha.1.1.lt_of_ne fun h => he (by simpa [← h, hid] using hx)
  have hs : MapsTo (fun s => Φ s (Φ (-a) x)) (Ioc 0 a) Ω := by
    intro s hs
    change Φ s (Φ (-a) x) ∈ Ω
    rw [← hadd, show s + -a = -(a - s) by ring]
    by_contra hn
    have hb : a - s ∈ bad :=
      ⟨⟨sub_nonneg.mpr hs.2, (sub_le_self _ hs.1.le).trans ha.1.2⟩, hn⟩
    exact (sub_lt_self a hs.1).not_ge (hmin hb)
  refine ⟨a, hpos, ?_, fun _ h => hs h⟩
  rw [hΩ.frontier_eq]
  refine ⟨?_, he⟩
  have hm : 0 ∈ closure (Ioc (0:ℝ) a) := by
    rw [closure_Ioc hpos.ne]
    exact left_mem_Icc.mpr hpos.le
  simpa [hid] using hs.closure (hc _) hm

/-- The stream function excludes the two wall arcs where it takes an
extremal value. At a first entry the outward derivative of any defining
function, negative inside, is nonpositive. This excludes the outlet. -/
theorem wall_entry_mem {lo hi : ℝ} {ρ : Plane → ℝ} {z : Plane}
    (hψ : ∀ x ∈ closure Ω, HasFDerivAt ψ (dot (-turn (Z x))) x)
    (hrange : ∀ x ∈ Ω, ψ x ∈ Ioo lo hi)
    (hρ : ∀ x ∈ Ω, ρ x ≤ 0)
    (hwall : ∀ x ∈ frontier Ω, ψ x ∈ Ioo lo hi → x ∈ ξ '' I ∨
      (ρ x = 0 ∧ ∃ D : Plane →L[ℝ] ℝ, HasFDerivAt ρ D x ∧ 0 < D (Z x)))
    (hid : Φ 0 z = z)
    (hcurve : ∀ t, HasDerivAt (fun r => Φ r z) (Z (Φ t z)) t)
    (hz : z ∈ frontier Ω) (ha : 0 < a)
    (hs : ∀ s ∈ Ioc 0 a, Φ s z ∈ Ω) : z ∈ ξ '' I := by
  have hstay : MapsTo (fun r => Φ r z) (Icc 0 a) (closure Ω) := by
    intro t ht
    rcases ht.1.eq_or_lt with e | h
    · simpa [← e, hid] using hz.1
    · exact subset_closure (hs t ⟨h, ht.2⟩)
  have he := stream_conserved ha.le hψ (fun t _ => hcurve t) hstay
  change ψ (Φ a z) = ψ (Φ 0 z) at he
  rw [hid] at he
  rcases hwall z hz (he ▸ hrange _ (hs a ⟨ha, le_rfl⟩)) with h | ⟨heq, D, hd, hpos⟩
  · exact h
  have hd' := hd.comp_hasDerivAt_of_eq 0 (hcurve 0) hid.symm
  rw [hid] at hd'
  apply False.elim
  apply hpos.not_ge
  apply le_of_tendsto hd'.tendsto_slope_zero_right
  refine Filter.Eventually.mono (Ioc_mem_nhdsGT ha) ?_
  intro t ht
  simp only [Function.comp_apply, zero_add, hid, heq, sub_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (hρ _ (hs _ ht))

/-- The flow law and the first contact argument give a bijection.
The wall hypothesis is proved by `wall_entry_mem` for the two-arc geometry. -/
theorem entrance_bijOn (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω))
    (hH : ∀ x ∈ closure Ω, HasFDerivAt H (dot (Z x)) x)
    (hZ : ContinuousOn Z (closure Ω)) (hzero : ∀ x ∈ closure Ω, Z x ≠ 0)
    (hid : ∀ z, Φ 0 z = z) (hadd : ∀ s t z, Φ (s + t) z = Φ s (Φ t z))
    (hcurve : ∀ z t, HasDerivAt (fun r => Φ r z) (Z (Φ t z)) t)
    (hξ : InjOn ξ I) (hwall : ∀ y ∈ I, ξ y ∉ Ω)
    (hgate : ∀ z ∈ frontier Ω, ∀ a : ℝ, 0 < a →
      (∀ s ∈ Ioc 0 a, Φ s z ∈ Ω) → z ∈ ξ '' I) :
    BijOn (entrance Φ ξ) (strip Ω I Φ ξ) Ω := by
  refine ⟨fun u hu => hu.2.2 _ ⟨hu.1, le_rfl⟩,
    entrance_injOn hid hadd hξ hwall, ?_⟩
  intro x hx
  obtain ⟨a, ha, hz, hs⟩ := first_entrance hΩ hK hH hZ hzero hid hadd hcurve hx
  obtain ⟨y, hy, hyz⟩ := hgate _ hz a ha hs
  refine ⟨(a, y), ⟨ha, hy, ?_⟩, ?_⟩
  · simpa only [hyz] using hs
  · change Φ a (ξ y) = x
    rw [hyz, ← hadd, add_neg_cancel, hid]

open scoped Topology

/-- Evaluating a trajectory at a fixed fraction of the travel time
is continuous in both the label and the fraction. -/
private theorem rescale_continuous :
    Continuous (fun p : Plane × ℝ => (p.2 * p.1.1, p.1.2)) :=
  (continuous_snd.mul continuous_fst.fst).prodMk continuous_fst.snd

/-- A strictly negative derivative of a defining function at the inlet
puts all sufficiently short positive trajectories inside the domain,
locally uniformly in the inlet label. -/
theorem transverse_inlet {ρ : Plane → ℝ} {dρ : Plane → Plane →L[ℝ] ℝ}
    (hΩ : ∀ x, ρ x < 0 → x ∈ Ω) (hI : IsOpen I)
    (hρ : ∀ x, HasFDerivAt ρ (dρ x) x)
    (hdρ : Continuous dρ) (hZ : Continuous Z)
    (hwall : ∀ y ∈ I, ρ (ξ y) = 0)
    (hin : ∀ y ∈ I, dρ (ξ y) (Z (ξ y)) < 0)
    (hid : ∀ z, Φ 0 z = z)
    (hcurve : ∀ z t, HasDerivAt (fun r => Φ r z) (Z (Φ t z)) t)
    (hE : ∀ u : Plane, u.2 ∈ I → ContinuousAt (entrance Φ ξ) u) :
    ∀ y ∈ I, ∀ᶠ u : Plane in 𝓝 (0, y), 0 < u.1 → entrance Φ ξ u ∈ Ω := by
  intro y hy
  let g : Plane → ℝ := fun u => dρ (entrance Φ ξ u) (Z (entrance Φ ξ u))
  have hc : ContinuousAt g (0,y) :=
    (hdρ.continuousAt.comp (hE (0,y) hy)).clm_apply (hZ.continuousAt.comp (hE (0,y) hy))
  have hn : g (0,y) < 0 := by simpa [g, entrance, hid] using hin y hy
  have hu : ∀ᶠ u : Plane in 𝓝 (0,y), ∀ r ∈ Icc (0:ℝ) 1, g (r*u.1, u.2) < 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r _
    have hcont : ContinuousAt (fun p : Plane × ℝ => (p.2 * p.1.1, p.1.2)) ((0,y), r) :=
      rescale_continuous.continuousAt
    have hlim : Tendsto (fun p : Plane × ℝ => (p.2 * p.1.1, p.1.2))
        (𝓝 ((0,y),r)) (𝓝 (0,y)) := by
      simpa [ContinuousAt] using hcont
    exact hlim.eventually (hc.eventually (gt_mem_nhds hn))
  refine (hu.and (continuous_snd.continuousAt.eventually (hI.eventually_mem hy))).mono ?_
  intro u h hp
  have hder (t : ℝ) :
      HasDerivAt (fun s => ρ (Φ s (ξ u.2))) (g (t,u.2)) t :=
    (hρ _).comp_hasDerivAt t (hcurve _ _)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope _ _ hp
    (fun t _ => (hder t).continuousAt.continuousWithinAt) (fun t _ => hder t)
  have hneg := h.1 (t/u.1)
    ⟨div_nonneg ht.1.le hp.le, (div_le_one hp).mpr ht.2.le⟩
  rw [div_mul_cancel₀ _ hp.ne', he, hid, hwall _ h.2, sub_zero, sub_zero] at hneg
  apply hΩ
  have hlt := (div_lt_iff₀ hp).mp hneg
  rw [zero_mul] at hlt
  exact hlt

/-- Compactness of the normalized time interval lets us combine the
local inlet condition at time zero with openness at every later point. -/
theorem isOpen_strip (hΩ : IsOpen Ω) (hI : IsOpen I)
    (hE : ∀ u : Plane, u.2 ∈ I → ContinuousAt (entrance Φ ξ) u)
    (hin : ∀ y ∈ I, ∀ᶠ u : Plane in 𝓝 (0, y), 0 < u.1 → entrance Φ ξ u ∈ Ω) :
    IsOpen (strip Ω I Φ ξ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  have hpos : ∀ᶠ v : Plane in 𝓝 u, 0 < v.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds hu.1)
  have hI' : ∀ᶠ v : Plane in 𝓝 u, v.2 ∈ I :=
    continuous_snd.continuousAt.eventually (hI.eventually_mem hu.2.1)
  have hstay : ∀ᶠ v : Plane in 𝓝 u, ∀ r ∈ Icc (0:ℝ) 1,
      0 < r*v.1 → entrance Φ ξ (r*v.1, v.2) ∈ Ω := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r hr
    have hlim : Tendsto (fun p : Plane × ℝ => (p.2 * p.1.1, p.1.2))
        (𝓝 (u,r)) (𝓝 (r*u.1, u.2)) := rescale_continuous.continuousAt
    rcases hr.1.eq_or_lt with e | h
    · rw [← e, zero_mul] at hlim
      subst r
      exact hlim.eventually (hin u.2 hu.2.1)
    · have hm : entrance Φ ξ (r*u.1, u.2) ∈ Ω :=
        hu.2.2 _ ⟨mul_pos h hu.1, mul_le_of_le_one_left hu.1.le hr.2⟩
      exact (hlim.eventually ((hE (r*u.1, u.2) hu.2.1).eventually
        (hΩ.eventually_mem hm))).mono fun _ h' _ => h'
  refine ((hpos.and hI').and hstay).mono ?_
  intro v hv
  refine ⟨hv.1.1, hv.1.2, ?_⟩
  intro s hs
  have h := hv.2 (s/v.1)
    ⟨div_nonneg hs.1.le hv.1.1.le, (div_le_one hv.1.1).mpr hs.2⟩
  rw [div_mul_cancel₀ _ hv.1.1.ne'] at h
  exact h hs.1

/-- A final time larger than every elapsed travel time can be chosen
before choosing the target. -/
theorem exists_final_time (hK : IsCompact (closure Ω)) (hne : Ω.Nonempty)
    (hH : ∀ x ∈ closure Ω, HasFDerivAt H (dot (Z x)) x)
    (hZ : ContinuousOn Z (closure Ω)) (hzero : ∀ x ∈ closure Ω, Z x ≠ 0)
    (hid : ∀ z, Φ 0 z = z)
    (hcurve : ∀ z t, HasDerivAt (fun r => Φ r z) (Z (Φ t z)) t)
    (hξ : ∀ y ∈ I, ξ y ∈ closure Ω) :
    ∃ S : ℝ, 0 < S ∧ ∀ u ∈ strip Ω I Φ ξ, u.1 < S := by
  obtain ⟨T, hT, hbound⟩ := uniform_transit_bound hK (hne.mono subset_closure) hH hZ hzero
  refine ⟨T+1, by linarith, ?_⟩
  intro u hu
  have hstay : MapsTo (fun r => Φ r (ξ u.2)) (Icc 0 u.1) (closure Ω) := by
    intro t ht
    rcases ht.1.eq_or_lt with e | h
    · simpa [← e, hid] using hξ u.2 hu.2.1
    · exact subset_closure (hu.2.2 t ⟨h, ht.2⟩)
  have := hbound hu.1.le (fun t _ => hcurve _ t) hstay
  linarith

/-- Exit time of the first passage. -/
def duration (Ω : Set Plane) (I : Set ℝ) (Φ : ℝ → Plane → Plane)
    (ξ : ℝ → Plane) (y : ℝ) : ℝ :=
  sSup {t | (t,y) ∈ strip Ω I Φ ξ}

/-- Each vertical section of the open strip is an interval, and its
finite upper endpoint is a first return to the boundary. -/
theorem first_exit {S y : ℝ} (hy : y ∈ I)
    (hD : IsOpen (strip Ω I Φ ξ)) (hS : ∀ u ∈ strip Ω I Φ ξ, u.1 < S)
    (hin : ∀ᶠ u : Plane in 𝓝 (0, y), 0 < u.1 → entrance Φ ξ u ∈ Ω)
    (hc : Continuous (fun t => Φ t (ξ y))) :
    0 < duration Ω I Φ ξ y ∧ duration Ω I Φ ξ y ≤ S ∧
      (∀ t, (t,y) ∈ strip Ω I Φ ξ ↔ t ∈ Ioo 0 (duration Ω I Φ ξ y)) ∧
      Φ (duration Ω I Φ ξ y) (ξ y) ∈ frontier Ω := by
  let A := {t | (t,y) ∈ strip Ω I Φ ξ}
  let L := duration Ω I Φ ξ y
  have hcont : Continuous (fun t : ℝ => (t,y)) := continuous_id.prodMk continuous_const
  have hne : A.Nonempty := by
    have hi : ∀ᶠ t : ℝ in 𝓝 0, 0 < t → Φ t (ξ y) ∈ Ω :=
      hcont.continuousAt.eventually hin
    obtain ⟨a,b,hab,hsub⟩ := hi.exists_Ioo_subset
    obtain ⟨t, ht, htb⟩ := exists_between hab.2
    exact ⟨t, ht, hy, fun s hs =>
      hsub ⟨hab.1.trans hs.1, hs.2.trans_lt htb⟩ hs.1⟩
  have hupper : S ∈ upperBounds A := fun t ht => (hS (t,y) ht).le
  have hb : BddAbove A := ⟨S, hupper⟩
  have hL : 0 < L := by
    obtain ⟨t,ht⟩ := hne
    exact lt_of_lt_of_le ht.1 (le_csSup hb ht)
  have hiff (t : ℝ) : (t,y) ∈ strip Ω I Φ ξ ↔ t ∈ Ioo 0 L := by
    constructor
    · intro ht
      have hA : IsOpen A := hD.preimage hcont
      obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hA.mem_nhds ht)
      obtain ⟨s,hst,hsb⟩ := exists_between hab.2
      exact ⟨ht.1, hst.trans_le (le_csSup hb (hsub ⟨hab.1.trans hst, hsb⟩))⟩
    · intro ht
      obtain ⟨s,hs,hst⟩ := exists_lt_of_lt_csSup hne ht.2
      exact ⟨ht.1, hy, fun r hr => hs.2.2 r ⟨hr.1, hr.2.trans hst.le⟩⟩
  have hstay : MapsTo (fun t => Φ t (ξ y)) (Ioo 0 L) Ω :=
    fun t ht => ((hiff t).mpr ht).2.2 _ ⟨ht.1, le_rfl⟩
  refine ⟨hL, csSup_le hne hupper, hiff, hstay.closure hc ?_, ?_⟩
  · rw [closure_Ioo hL.ne]
    exact right_mem_Icc.mpr hL.le
  intro h
  have hl : (L,y) ∈ strip Ω I Φ ξ := by
    refine ⟨hL, hy, ?_⟩
    intro s hs
    rcases hs.2.eq_or_lt with e | hlt
    · exact e.symm ▸ interior_subset h
    exact hstay ⟨hs.1, hlt⟩
  exact (lt_irrefl L) ((hiff L).mp hl).2

/-- At the first exit the trajectory meets the outlet. A strict
negative derivative of a defining function would contradict the sign
of its difference quotients from the left. -/
theorem wall_exit_mem {lo hi : ℝ} {ρ : Plane → ℝ} {O : Set Plane}
    (hψ : ∀ x ∈ closure Ω, HasFDerivAt ψ (dot (-turn (Z x))) x)
    (hrange : ∀ x ∈ Ω, ψ x ∈ Ioo lo hi)
    (hρ : ∀ x ∈ Ω, ρ x ≤ 0)
    (hwall : ∀ x ∈ frontier Ω, ψ x ∈ Ioo lo hi → x ∈ O ∨
      (ρ x = 0 ∧ ∃ D : Plane →L[ℝ] ℝ, HasFDerivAt ρ D x ∧ D (Z x) < 0))
    (hcurve : ∀ t, HasDerivAt γ (Z (γ t)) t)
    (ha : 0 < a) (hs : ∀ t ∈ Ioo 0 a, γ t ∈ Ω)
    (hz : γ a ∈ frontier Ω) : γ a ∈ O := by
  obtain ⟨b,hb,hba⟩ := exists_between ha
  have hstay : MapsTo γ (Icc b a) (closure Ω) := by
    intro t ht
    rcases ht.2.eq_or_lt with e | h
    · exact e.symm ▸ hz.1
    · exact subset_closure (hs t ⟨hb.trans_le ht.1, h⟩)
  have he := stream_conserved hba.le hψ (fun t _ => hcurve t) hstay
  rcases hwall _ hz (he.symm ▸ hrange _ (hs b ⟨hb,hba⟩)) with h | ⟨heq,D,hd,hneg⟩
  · exact h
  apply False.elim
  apply hneg.not_ge
  apply ge_of_tendsto (hd.comp_hasDerivAt a (hcurve a)).tendsto_slope_zero_left
  refine Filter.Eventually.mono (Ioo_mem_nhdsLT (neg_lt_zero.mpr ha)) ?_
  intro t ht
  simp only [Function.comp_apply, heq, sub_zero, smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.2.le)
    (hρ _ (hs _ ⟨by linarith [ht.1], by linarith [ht.2]⟩))

variable {D : Set Plane} {f : Plane → Plane}

open scoped ContDiff

/-- The first exit varies smoothly with the inlet label. Here `F` is a
defining function evaluated along the flow. The interval description
is the conclusion of `first_exit`. Openness of the strip gives lower
semicontinuity. Just beyond a transverse exit `F` is positive, giving
upper semicontinuity. The inverse function theorem then applies to
`(t,y) ↦ (F(t,y),y)`. -/
theorem smooth_duration {F : Plane → ℝ}
    (hI : IsOpen I) (hD : IsOpen (strip Ω I Φ ξ))
    (hsec : ∀ y ∈ I, 0 < duration Ω I Φ ξ y ∧
      ∀ t, (t,y) ∈ strip Ω I Φ ξ ↔ t ∈ Ioo 0 (duration Ω I Φ ξ y))
    (hF : ∀ u : Plane, u.2 ∈ I → ContDiffAt ℝ ∞ F u)
    (hin : ∀ u ∈ strip Ω I Φ ξ, F u < 0)
    (hout : ∀ y ∈ I, F (duration Ω I Φ ξ y,y) = 0)
    (htrans : ∀ y ∈ I, ∃ v : ℝ, 0 < v ∧
      HasDerivAt (fun t => F (t,y)) v (duration Ω I Φ ξ y)) :
    ContDiffOn ℝ ∞ (duration Ω I Φ ξ) I := by
  intro y hy
  let L := duration Ω I Φ ξ
  have hL : 0 < L y := (hsec y hy).1
  obtain ⟨v,hv,hd⟩ := htrans y hy
  have hc : ContinuousAt L y := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨t,ht,hlt⟩ := exists_between (max_lt (show a < L y from ha) hL)
      have hm := ((hsec y hy).2 t).mpr ⟨(max_lt_iff.mp ht).2, hlt⟩
      have c : ContinuousAt (fun z : ℝ => (t,z)) y := continuousAt_const.prodMk continuousAt_id
      refine ((hI.eventually_mem hy).and (c.eventually (hD.eventually_mem hm))).mono ?_
      intro z hz
      exact (max_lt_iff.mp ht).1.trans (((hsec z hz.1).2 t).mp hz.2).2
    · intro a ha
      have hq := hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hv)
      have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 (a-L y) :=
        Ioo_mem_nhdsGT (sub_pos.mpr ha)
      obtain ⟨d,hp,hd'⟩ := (hq.and hi).exists
      have hp' : 0 < F (L y + d, y) := by
        change 0 < d⁻¹ * (F (L y+d,y) - F (L y,y)) at hp
        rw [hout y hy, sub_zero] at hp
        exact pos_of_mul_pos_right hp (inv_nonneg.mpr hd'.1.le)
      have c : ContinuousAt (fun z : ℝ => F (L y + d,z)) y :=
        (hF (L y+d,y) hy).continuousAt.comp (f := fun z : ℝ => (L y+d,z))
          (continuousAt_const.prodMk continuousAt_id)
      refine ((hI.eventually_mem hy).and (c.eventually (lt_mem_nhds hp'))).mono ?_
      intro z hz
      have hu : L z ≤ L y + d := by
        by_contra! hg
        exact hz.2.not_gt (hin (L y + d,z)
          (((hsec z hz.1).2 _).mpr ⟨add_pos hL hd'.1, hg⟩))
      exact hu.trans_lt (by linarith [hd'.2])
  let P := (L y,y)
  let G : Plane → Plane := fun u => (F u,u.2)
  have hs : ContDiffAt ℝ ∞ G P := (hF P hy).prodMk contDiffAt_snd
  have hF' := ((hF P hy).differentiableAt (by simp)).hasFDerivAt
  have ht : fderiv ℝ F P (1,0) = v :=
    (hF'.comp_hasDerivAt (L y)
      ((hasDerivAt_id' (L y)).prodMk (hasDerivAt_const (L y) y))).unique hd
  let A := (fderiv ℝ F P).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hA : HasFDerivAt G A P := hF'.prodMk hasFDerivAt_snd
  have hdet : LinearMap.det A.toLinearMap ≠ 0 := by
    rw [det_columns]
    simp [area, A, ht, hv.ne']
  let e := A.toContinuousLinearEquivOfDetNeZero hdet
  have hG : HasFDerivAt G (e : Plane →L[ℝ] Plane) P := by
    simpa [e] using hA
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let g := hs.localInverse hG hn
  have hg : ContDiffAt ℝ ∞ g (0,y) := by
    have he : G P = (0,y) := Prod.ext (hout y hy) rfl
    rw [← he]
    exact hs.to_localInverse hG hn
  have hi : ∀ᶠ u in 𝓝 P, g (G u) = u :=
    (hs.hasStrictFDerivAt' hG hn).eventually_left_inverse
  have hpair : ContinuousAt (fun z => (L z,z)) y := hc.prodMk continuousAt_id
  have hparam : ContDiffAt ℝ ∞ (fun z : ℝ => ((0:ℝ),z)) y :=
    contDiffAt_const.prodMk contDiffAt_id
  refine ContDiffAt.contDiffWithinAt ((hg.comp y hparam).fst.congr_of_eventuallyEq ?_)
  refine ((hI.eventually_mem hy).and (hpair.eventually hi)).mono ?_
  intro z hz
  have he : G (L z,z) = (0,z) := Prod.ext (hout z hz.1) rfl
  change L z = (g (0,z)).1
  rw [← he, hz.2]

/-- A smooth bijective chart with nonzero determinant has a smooth
inverse. The local inverses provided by the inverse function theorem
agree with the inverse of the chart by injectivity. -/
theorem smooth_inverse (hD : IsOpen D) (hbij : BijOn f D Ω)
    (hsm : ContDiffOn ℝ ∞ f D)
    (hdet : ∀ x ∈ D, LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0) :
    ContDiffOn ℝ ∞ (Function.invFunOn f D) Ω := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
  have hs := hsm.contDiffAt (hD.mem_nhds hx)
  let e := (fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero (hdet x hx)
  have hF : HasFDerivAt f (e : Plane →L[ℝ] Plane) x := by
    rw [show (e : Plane →L[ℝ] Plane) = fderiv ℝ f x from
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _]
    exact (hs.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hc := hs.to_localInverse hF hn
  refine ContDiffAt.contDiffWithinAt (hc.congr_of_eventuallyEq ?_)
  have hm := hc.continuousAt.eventually (hD.eventually_mem
    (show hs.localInverse hF hn (f x) ∈ D by rwa [hs.localInverse_apply_image hF hn]))
  refine (hm.and (hs.hasStrictFDerivAt' hF hn).eventually_right_inverse).mono ?_
  intro w hw
  calc
    Function.invFunOn f D w = Function.invFunOn f D (f (hs.localInverse hF hn w)) :=
      congrArg _ hw.2.symm
    _ = _ := hbij.injOn.leftInvOn_invFunOn hw.1

/-- Zero extension is smooth because the preimage of the support
lies in a compact subset of the open chart. -/
theorem compact_pullback (hD : IsOpen D) (hbij : BijOn f D Ω)
    (hsm : ContDiffOn ℝ ∞ f D)
    (hi : ContinuousOn (Function.invFunOn f D) Ω)
    {w : Plane → ℝ} (hw : ContDiff ℝ ∞ w)
    (hcompact : HasCompactSupport w) (hs : tsupport w ⊆ Ω) :
    ContDiff ℝ ∞ (D.indicator (w ∘ f)) ∧ HasCompactSupport (D.indicator (w ∘ f)) ∧
      tsupport (D.indicator (w ∘ f)) ⊆ D := by
  let K := Function.invFunOn f D '' tsupport w
  have hK : IsCompact K := IsCompact.image_of_continuousOn hcompact (hi.mono hs)
  have hKD : K ⊆ D := image_subset_iff.mpr (fun _ hx => hbij.surjOn.mapsTo_invFunOn (hs hx))
  have hsub : Function.support (D.indicator (w ∘ f)) ⊆ K := by
    intro u hu
    have huD : u ∈ D := by
      by_contra hn
      exact hu (indicator_of_notMem hn _)
    refine ⟨f u, subset_closure ?_, hbij.injOn.leftInvOn_invFunOn huD⟩
    rw [Function.mem_support, indicator_of_mem huD] at hu
    exact hu
  have hsupp : tsupport (D.indicator (w ∘ f)) ⊆ D :=
    (closure_minimal hsub hK.isClosed).trans hKD
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,
    HasCompactSupport.of_support_subset_isCompact hK hsub, hsupp⟩
  intro u
  by_cases hu : u ∈ D
  · have hc := hw.contDiffAt.comp u (hsm.contDiffAt (hD.mem_nhds hu))
    exact hc.congr_of_eventuallyEq
      ((hD.eventually_mem hu).mono (fun _ h => indicator_of_mem h _))
  · have hn : u ∉ tsupport (D.indicator (w ∘ f)) := fun h => hu (hsupp h)
    exact contDiff_const.contDiffAt.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hn)

/-- At final time `S`, the coordinate `u.1` is elapsed travel time
if the input is the entry time, and conversely. -/
def reverseTime (S : ℝ) (u : Plane) : Plane := (S-u.1, u.2)

@[simp] theorem reverseTime_reverseTime (S : ℝ) (u : Plane) :
    reverseTime S (reverseTime S u) = u := by
  simp [reverseTime]

theorem smooth_reverseTime (S : ℝ) : ContDiff ℝ ∞ (reverseTime S) :=
  (contDiff_const.sub contDiff_fst).prodMk contDiff_snd

/-- Prescription of the incoming trace using the first interior passage and zero elsewhere. -/
def inflow (S : ℝ) (Ω : Set Plane) (I : Set ℝ) (Φ : ℝ → Plane → Plane)
    (ξ : ℝ → Plane) (w : Plane → ℝ) : Plane → ℝ :=
  (strip Ω I Φ ξ).indicator (w ∘ entrance Φ ξ) ∘ reverseTime S

/-- With the time and the flow fixed, prescription of the inlet data
is linear in the target. -/
def inflowLinear (S : ℝ) (Ω : Set Plane) (I : Set ℝ) (Φ : ℝ → Plane → Plane)
    (ξ : ℝ → Plane) : (Plane → ℝ) →ₗ[ℝ] (Plane → ℝ) where
  toFun := inflow S Ω I Φ ξ
  map_add' w v := by
    ext u
    by_cases h : reverseTime S u ∈ strip Ω I Φ ξ <;> simp [inflow, h]
  map_smul' c w := by
    ext u
    by_cases h : reverseTime S u ∈ strip Ω I Φ ξ <;> simp [inflow, h]

@[simp] theorem inflowLinear_apply (S : ℝ) (Ω : Set Plane) (I : Set ℝ)
    (Φ : ℝ → Plane → Plane) (ξ : ℝ → Plane) (w : Plane → ℝ) :
    inflowLinear S Ω I Φ ξ w = inflow S Ω I Φ ξ w := rfl

/-- Smoothness and compact support of the prescribed inflow. -/
theorem smooth_inflow {S : ℝ}
    (hD : IsOpen (strip Ω I Φ ξ)) (hbij : BijOn (entrance Φ ξ) (strip Ω I Φ ξ) Ω)
    (hsm : ContDiffOn ℝ ∞ (entrance Φ ξ) (strip Ω I Φ ξ))
    (hdet : ∀ x ∈ strip Ω I Φ ξ,
      LinearMap.det (fderiv ℝ (entrance Φ ξ) x).toLinearMap ≠ 0)
    (hS : ∀ u ∈ strip Ω I Φ ξ, u.1 < S)
    {w : Plane → ℝ} (hw : ContDiff ℝ ∞ w)
    (hcompact : HasCompactSupport w) (hs : tsupport w ⊆ Ω) :
    ContDiff ℝ ∞ (inflow S Ω I Φ ξ w) ∧ HasCompactSupport (inflow S Ω I Φ ξ w) ∧
      tsupport (inflow S Ω I Φ ξ w) ⊆ Ioo 0 S ×ˢ I := by
  let B := (strip Ω I Φ ξ).indicator (w ∘ entrance Φ ξ)
  have hi := smooth_inverse hD hbij hsm hdet
  obtain ⟨hB, hK, hsub⟩ := compact_pullback hD hbij hsm hi.continuousOn hw hcompact hs
  have hC : IsCompact (reverseTime S '' tsupport B) :=
    IsCompact.image hK (smooth_reverseTime S).continuous
  have hc : Function.support (inflow S Ω I Φ ξ w) ⊆ reverseTime S '' tsupport B := by
    intro u hu
    exact ⟨reverseTime S u, subset_closure hu, reverseTime_reverseTime S u⟩
  refine ⟨hB.comp (smooth_reverseTime S), HasCompactSupport.of_support_subset_isCompact hC hc,
    (closure_minimal hc hC.isClosed).trans ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have huD := hsub hu
  exact ⟨⟨sub_pos.mpr (hS u huD), sub_lt_self _ huD.1⟩, huD.2.1⟩

/-- A characteristic ending at any prescribed interior point reads
exactly the target from the inflow at its entry time. -/
theorem terminal_value {S : ℝ} (hbij : BijOn (entrance Φ ξ) (strip Ω I Φ ξ) Ω)
    (hS : ∀ u ∈ strip Ω I Φ ξ, u.1 < S) (w : Plane → ℝ) {x : Plane} (hx : x ∈ Ω) :
    ∃ s ∈ Ioo 0 S, ∃ y ∈ I, (S-s, y) ∈ strip Ω I Φ ξ ∧
      Φ (S-s) (ξ y) = x ∧ inflow S Ω I Φ ξ w (s, y) = w x := by
  obtain ⟨⟨t, y⟩, hu, rfl⟩ := hbij.surjOn hx
  refine ⟨S-t, ⟨sub_pos.mpr (hS _ hu), sub_lt_self _ hu.1⟩, y, hu.2.1, ?_⟩
  simp only [sub_sub_cancel, inflow, Function.comp_apply, reverseTime, indicator_of_mem hu]
  exact ⟨hu, rfl, trivial⟩
end Transit
end LocalizedBoundary
