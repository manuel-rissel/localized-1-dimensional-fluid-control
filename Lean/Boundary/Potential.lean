module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Boundary.Program
public import Boundary.Statement
public import Boundary.SteadyExtension

/-!
# From a stream function to the steady inlet flow

The field is the quarter-turn of the gradient of a smooth extension of
the stream function. On the fluid it is also a gradient. On the chart
we use exactly the combined flux of the two physical profiles. The chart
may run in either direction. Its speed cancels the factor 1/L in the
physical boundary values.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Filter Spatial
open scoped Topology

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}

/-- The two harmonic functions on the domain and their boundary data.
The stream is given by a smooth ambient extension. Constancy off the
closed control interval encodes the other connected arc of the wall. -/
structure PotentialData (c : Chart Ω Γ) where
  dom : Domain Ω Γ
  stream : Plane → ℝ
  potential : Plane → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) stream
  grad : ∀ x ∈ closure Ω, HasFDerivAt potential (Transit.dot (Extension.field stream x)) x
  nonzero : ∀ x ∈ closure Ω, Extension.field stream x ≠ 0
  flux : ∀ y ∈ Ioo (0:ℝ) 5,
    Transit.dot (c.n y 0, c.n y 1) (Extension.field stream (c.ξ y)) =
      (c.trace 1 (-(1/4)) y).1
  outer : ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo 1 4 → stream x = stream (c.ξ 1)

namespace PotentialData

variable (d : PotentialData c)

abbrev normal (c : Chart Ω Γ) (y : ℝ) : Plane := (c.n y 0,c.n y 1)

omit spatialPair in
theorem on_wall (hy : y ∈ Ioo (0:ℝ) 5) : c.ξ y ∈ frontier Ω :=
  c.wall (c.image hy)

omit spatialPair in
theorem deriv_pair (f : Plane → ℝ) (x v : Plane) :
    Transit.dot (gradient f x 0, gradient f x 1) v = fderiv ℝ f x v := by
  have hi := FlowAnalysis.PhysicalStress.clm_apply_coordinates (fderiv ℝ f x) v
  rw [hi]
  simp [Transit.dot, mul_comm]

omit spatialPair in
theorem deriv_normal {y : ℝ} {ρ : Plane → ℝ}
    (hn : c.n y = ‖gradient ρ (c.ξ y)‖⁻¹ • gradient ρ (c.ξ y)) (v : Plane) :
    Transit.dot (normal c y) v = ‖gradient ρ (c.ξ y)‖⁻¹ * fderiv ℝ ρ (c.ξ y) v := by
  rw [← deriv_pair ρ (c.ξ y) v]
  simp [Transit.dot, hn]
  ring

omit spatialPair in
/-- The defining function on one chart neighborhood vanishes at every
nearby wall point, even though other points may have different defining
functions in the definition of Chart. -/
theorem chart_zero_near {y : ℝ} {ρ : Plane → ℝ} (hy : y ∈ Ioo (0:ℝ) 5)
    (hρ : Continuous ρ) (hs : ∀ᶠ x in 𝓝 (c.ξ y), x ∈ Ω ↔ ρ x < 0) :
    ∀ᶠ u in 𝓝 y, ρ (c.ξ u) = 0 := by
  have hξ := (c.smooth.contDiffAt (isOpen_Ioo.mem_nhds hy)).continuousAt
  filter_upwards [hξ.eventually hs.eventually_nhds,isOpen_Ioo.eventually_mem hy] with u hu h
  obtain ⟨hcl,hout⟩ := on_wall (c := c) h
  apply le_antisymm
  · by_contra! hp
    obtain ⟨x,hx,he,hp'⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually
      (hu.and (hρ.continuousAt.eventually (lt_mem_nhds hp)))).exists
    exact (he.mp hx).not_ge hp'.le
  · by_contra! hn
    apply hout
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hu,hρ.continuousAt.eventually (gt_mem_nhds hn)]
      with x h₁ h₂ using h₁.mpr h₂

omit spatialPair in
theorem tangent (c : Chart Ω Γ) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 5) :
    Transit.dot (normal c y) (deriv c.ξ y) = 0 := by
  obtain ⟨ρ,hρ,_,_,hs,hn⟩ := c.normal y hy
  have h₀ := chart_zero_near hy hρ.continuous hs
  have hξ := ((c.smooth.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt
    (by simp)).hasDerivAt
  have he := ((hρ.differentiable (by simp) (c.ξ y)).hasFDerivAt.comp_hasDerivAt
    y hξ).unique ((hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq h₀)
  rw [deriv_normal hn, he, mul_zero]

omit spatialPair in
theorem area_normal (c : Chart Ω Γ) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 5) :
    |Transit.area (normal c y) (deriv c.ξ y)| = c.rate y := by
  have hu : Transit.speedSq (normal c y) = 1 := by
    have hh := congrArg (fun x : ℝ => x^2) (c.norm_normal hy)
    simpa [Transit.speedSq, normal, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] using hh
  have hv : Transit.speedSq (deriv c.ξ y) = c.rate y^2 := by
    have hh := congrArg (fun x : ℝ => x^2) (c.speed y hy)
    simpa [Transit.speedSq, vector, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] using hh
  have ht := tangent c hy
  have iden (x z : Plane) :
      Transit.area x z ^ 2 + Transit.dot x z ^ 2 = Transit.speedSq x * Transit.speedSq z := by
    simp [Transit.speedSq, Transit.area, Transit.dot]
    ring
  exact (sq_eq_sq₀ (abs_nonneg _) (c.rate_pos y).le).mp
    (by simpa [ht,hu,hv] using iden (normal c y) (deriv c.ξ y))

omit spatialPair in
theorem area_chart (c : Chart Ω Γ) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 5) (v : Plane) :
    |Transit.area v (deriv c.ξ y)| = c.rate y * |Transit.dot (normal c y) v| := by
  have hu : Transit.speedSq (normal c y) = 1 := by
    have hh := congrArg (fun x : ℝ => x^2) (c.norm_normal hy)
    simpa [Transit.speedSq, normal, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] using hh
  have iden (x z : Plane) : Transit.speedSq x * Transit.area v z =
      Transit.area x z * Transit.dot x v - Transit.area x v * Transit.dot x z := by
    simp [Transit.speedSq, Transit.area, Transit.dot]
    ring
  have h := iden (normal c y) (deriv c.ξ y)
  rw [hu, one_mul, tangent c hy, mul_zero, sub_zero] at h
  rw [h,abs_mul, area_normal c hy]

theorem normal_flux (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 5) :
    c.rate y * Transit.dot (normal c y) (Extension.field d.stream (c.ξ y)) =
      (GatePair.P₁ y).1 - (GatePair.P₂ y).1 / 4 := by
  rw [normal,d.flux y hy]
  have h := congrArg Prod.fst (c.trace_times_speed 1 (-(1/4)) y)
  simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at h
  rw [h]
  ring

theorem tangential_stream {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 5) :
    |deriv (d.stream ∘ c.ξ) y| = |(GatePair.P₁ y).1 - (GatePair.P₂ y).1 / 4| := by
  have hξ := ((c.smooth.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt
    (by simp)).hasDerivAt
  rw [← d.normal_flux y hy, abs_mul, abs_of_pos (c.rate_pos y), ← area_chart c hy,
    ((d.smooth.differentiable (by simp) (c.ξ y)).hasFDerivAt.comp_hasDerivAt y hξ).deriv]
  rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates (fderiv ℝ d.stream (c.ξ y)) (deriv c.ξ y)]
  rw [← abs_neg (Transit.area _ _)]
  congr 1
  simp [Transit.area, Extension.field]
  ring

omit spatialPair in
lemma inlet_sub : Ioo (1:ℝ) 2 ⊆ Ioo (0:ℝ) 5 :=
  Ioo_subset_Ioo (by norm_num) (by norm_num)

omit spatialPair in
lemma outlet_sub : Ioo (3:ℝ) 4 ⊆ Ioo (0:ℝ) 5 :=
  Ioo_subset_Ioo (by norm_num) (by norm_num)

/-- The two complementary wall arcs carry at most two stream values. -/
theorem wall_cases {x : Plane} (hx : x ∈ frontier Ω) :
    x ∈ c.ξ '' Ioo 1 2 ∨ x ∈ c.ξ '' Ioo 3 4 ∨
    d.stream x = d.stream (c.ξ 1) ∨ d.stream x = d.stream (c.ξ 2) := by
  by_cases h : x ∈ c.ξ '' Ioo 1 4
  · obtain ⟨y,⟨hl,hr⟩,rfl⟩ := h
    rcases lt_or_ge y 2 with hy | hy
    · exact Or.inl ⟨y,⟨hl,hy⟩,rfl⟩
    rcases lt_or_ge 3 y with hy' | hy'
    · exact Or.inr (Or.inl ⟨y,⟨hy',hr⟩,rfl⟩)
    right; right; right
    rcases hy.eq_or_lt with e | ht
    · rw [e]
    have hd (t : ℝ) (h : t ∈ Icc 2 y) : HasDerivAt (d.stream ∘ c.ξ) 0 t := by
      have hm : t ∈ Ioo (0:ℝ) 5 := by constructor <;> linarith [h.1,h.2]
      have hξ := (c.smooth.contDiffAt (isOpen_Ioo.mem_nhds hm)).differentiableAt (by simp)
      have hz := d.tangential_stream hm
      simp [GatePair.P₁, GatePair.P₂_off t (fun h' => h'.2.not_ge h.1)
        (fun h' => h'.1.not_ge (h.2.trans hy')), GatePair.f_off _ (fun h' => h'.2.not_ge h.1),
        GatePair.g_off _ (fun h' => h'.1.not_ge (h.2.trans hy'))] at hz
      exact ((d.smooth.differentiable (by simp) _).comp t hξ).hasDerivAt.congr_deriv hz
    obtain ⟨s, _, hs⟩ := exists_hasDerivAt_eq_slope (d.stream ∘ c.ξ) (fun _ => 0) ht
      (fun t h => (hd t h).continuousAt.continuousWithinAt)
      (fun t h => hd t (Ioo_subset_Icc_self h))
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hs.symm).resolve_right (sub_pos.mpr ht).ne')
  exact Or.inr (Or.inr (Or.inl (d.outer x hx h)))

lemma no_interior_extreme {x : Plane} (hx : x ∈ Ω) :
    ¬ IsExtrOn d.stream (closure Ω) x := by
  intro he
  have hz := (he.isLocalExtr (mem_of_superset (d.dom.isOpen.mem_nhds hx)
    subset_closure)).fderiv_eq_zero
  exact d.nonzero x (subset_closure hx) (by simp [Extension.field,hz])

theorem extremes {x : Plane} (hx : x ∈ closure Ω) (he : IsExtrOn d.stream (closure Ω) x) :
    d.stream x = d.stream (c.ξ 1) ∨ d.stream x = d.stream (c.ξ 2) := by
  have hf : x ∈ frontier Ω := ⟨hx,fun h => d.no_interior_extreme (interior_subset h) he⟩
  have zero (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 5) (h : c.ξ y = x) :
      (GatePair.P₁ y).1 - (GatePair.P₂ y).1 / 4 = 0 := by
    have hm : MapsTo c.ξ (Ioo 0 5) (closure Ω) := fun _ h => (on_wall h).1
    have hz := ((he.comp_of_mapsTo hm h).isLocalExtr (isOpen_Ioo.mem_nhds hy)).deriv_eq_zero
    exact abs_eq_zero.mp (by rw [← d.tangential_stream hy,hz,abs_zero])
  rcases d.wall_cases hf with ⟨y,hy,h⟩ | ⟨y,hy,h⟩ | h
  · exact False.elim ((GatePair.inlet_flux y hy).2.2.ne (zero y (inlet_sub hy) h))
  · exact False.elim ((GatePair.outlet_flux y hy).2.2.ne' (zero y (outlet_sub hy) h))
  exact h

/-- An interior streamline cannot reach either closed wall arc. -/
theorem open_gates {x z : Plane} (hx : x ∈ Ω) (hz : z ∈ frontier Ω)
    (he : d.stream x = d.stream z) : z ∈ c.ξ '' Ioo 1 2 ∨ z ∈ c.ξ '' Ioo 3 4 := by
  rcases d.wall_cases hz with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  have hk := d.dom.bounded.isCompact_closure
  have hn := d.dom.nonempty.mono subset_closure
  obtain ⟨p,hp,hmin⟩ := hk.exists_isMinOn hn d.smooth.continuous.continuousOn
  obtain ⟨q,hq,hmax⟩ := hk.exists_isMaxOn hn d.smooth.continuous.continuousOn
  have h₁ : d.stream p < d.stream x :=
    (hmin (subset_closure hx)).lt_of_ne fun e =>
      d.no_interior_extreme hx (Or.inl (show IsMinOn d.stream (closure Ω) x from
        fun _ hm => e ▸ hmin hm))
  have h₂ : d.stream x < d.stream q :=
    (hmax (subset_closure hx)).lt_of_ne fun e =>
      d.no_interior_extreme hx (Or.inr (show IsMaxOn d.stream (closure Ω) x from
        fun _ hm => e.symm ▸ hmax hm))
  exfalso
  rcases d.extremes hp hmin.isExtrOn with h₃|h₃ <;>
    rcases d.extremes hq hmax.isExtrOn with h₄|h₄ <;> rcases h with h|h <;> linarith

variable (f : Extension.Flow (closure Ω) d.stream)

theorem stream_deriv (x : Plane) (hx : x ∈ closure Ω) :
    HasFDerivAt d.stream (Transit.dot (-Transit.turn (f.Z x))) x := by
  rw [f.agree x hx]
  apply (d.smooth.differentiable (by simp) x).hasFDerivAt.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates (fderiv ℝ d.stream x) v]
  simp [Transit.dot,Transit.turn,Extension.field,mul_comm]

theorem defining_flux {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 5) {ρ : Plane → ℝ}
    (hn : c.n y = ‖gradient ρ (c.ξ y)‖⁻¹ • gradient ρ (c.ξ y)) :
    c.rate y * (‖gradient ρ (c.ξ y)‖⁻¹ * fderiv ℝ ρ (c.ξ y) (f.Z (c.ξ y))) =
      (GatePair.P₁ y).1 - (GatePair.P₂ y).1 / 4 := by
  rw [← deriv_normal hn, f.agree _ (on_wall hy).1, d.normal_flux y hy]

/-- Conservation rules out the two constant arcs. At the outlet the
strictly positive derivative contradicts the interior right-hand slopes. -/
theorem first_contact (z : Plane) (hz : z ∈ frontier Ω) (a : ℝ) (ha : 0 < a)
    (hs : ∀ s ∈ Ioc 0 a, f.Φ s z ∈ Ω) : z ∈ c.ξ '' Ioo 1 2 := by
  have hstay : MapsTo (fun r => f.Φ r z) (Icc 0 a) (closure Ω) := by
    intro t ht
    rcases ht.1.eq_or_lt with e | h
    · simpa [← e, f.identity] using hz.1
    · exact subset_closure (hs t ⟨h, ht.2⟩)
  have he := Transit.stream_conserved ha.le (d.stream_deriv f) (fun t _ => f.curve z t) hstay
  change d.stream (f.Φ a z) = d.stream (f.Φ 0 z) at he
  rw [f.identity] at he
  rcases d.open_gates (hs a ⟨ha, le_rfl⟩) hz he with h | ⟨y,hy,rfl⟩
  · exact h
  obtain ⟨ρ,hρ,hzero,_,hl,hn⟩ := c.normal y (outlet_sub hy)
  have hpos := (GatePair.outlet_flux y hy).2.2
  rw [← d.defining_flux f (outlet_sub hy) hn] at hpos
  have hp := pos_of_mul_pos_right (pos_of_mul_pos_right hpos (c.rate_pos y).le)
    (inv_nonneg.mpr (norm_nonneg _))
  have hid := f.identity (c.ξ y)
  have hd := (hρ.differentiable (by simp) (c.ξ y)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (f.curve _ 0) hid.symm
  rw [hid] at hd
  have hc : Tendsto (fun t => f.Φ t (c.ξ y)) (𝓝[>] 0) (𝓝 (c.ξ y)) := by
    simpa only [hid] using ((f.curve (c.ξ y) 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))
  exfalso
  apply hp.not_ge
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [Ioc_mem_nhdsGT ha,hc.eventually hl] with t ht hl'
  simp only [Function.comp_apply, zero_add, hid, hzero, sub_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (hl'.mp (hs _ ht)).le

theorem regular (u : Plane) (hu : u.2 ∈ Ioo (1:ℝ) 2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Transit.entrance f.Φ c.ξ) u :=
  f.joint.contDiffAt.comp u (contDiffAt_fst.prodMk
    ((c.smooth.contDiffAt (isOpen_Ioo.mem_nhds (inlet_sub hu))).comp u contDiffAt_snd))

/-- A local defining function suffices for uniform transversality near
one inlet label. We need no global choice of a signed distance function. -/
theorem inward (y : ℝ) (hy : y ∈ Ioo (1:ℝ) 2) :
    ∀ᶠ u : Plane in 𝓝 (0,y), 0 < u.1 → Transit.entrance f.Φ c.ξ u ∈ Ω := by
  obtain ⟨ρ,hρ,_,_,hs,hn⟩ := c.normal y (inlet_sub hy)
  have hwall := chart_zero_near (inlet_sub hy) hρ.continuous hs
  have hneg := (GatePair.inlet_flux y hy).2.2
  rw [← d.defining_flux f (inlet_sub hy) hn] at hneg
  have hin := neg_of_mul_neg_right (neg_of_mul_neg_right hneg (c.rate_pos y).le)
    (inv_nonneg.mpr (norm_nonneg _))
  let E := Transit.entrance f.Φ c.ξ
  let g : Plane → ℝ := fun u => fderiv ℝ ρ (E u) (f.Z (E u))
  have hE : ContinuousAt E (0,y) := (d.regular f _ hy).continuousAt
  have he : E (0,y) = c.ξ y := f.identity _
  have hc : ContinuousAt g (0,y) :=
    ((hρ.continuous_fderiv (by simp)).continuousAt.comp hE).clm_apply
      (f.smooth.continuous.continuousAt.comp hE)
  have hg : g (0,y) < 0 := by simpa [g, he] using hin
  have hu : ∀ᶠ u : Plane in 𝓝 (0,y), ∀ r ∈ Icc (0:ℝ) 1, g (r*u.1, u.2) < 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r _
    have hcont : ContinuousAt (fun p : Plane × ℝ => (p.2 * p.1.1, p.1.2)) ((0,y), r) :=
      ((continuous_snd.mul continuous_fst.fst).prodMk continuous_fst.snd).continuousAt
    have hlim : Tendsto (fun p : Plane × ℝ => (p.2 * p.1.1, p.1.2))
        (𝓝 ((0,y),r)) (𝓝 (0,y)) := by
      simpa [ContinuousAt] using hcont
    exact hlim.eventually (hc.eventually (gt_mem_nhds hg))
  rw [← he] at hs
  filter_upwards [hu,continuous_snd.continuousAt.eventually hwall,hE.eventually hs]
    with u hu' hw hs' hp
  have hder (t : ℝ) :
      HasDerivAt (fun s => ρ (f.Φ s (c.ξ u.2))) (g (t,u.2)) t :=
    (hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (f.curve _ _)
  obtain ⟨t, ht, hsl⟩ := exists_hasDerivAt_eq_slope _ _ hp
    (fun t _ => (hder t).continuousAt.continuousWithinAt) (fun t _ => hder t)
  have hlt := hu' (t/u.1) ⟨div_nonneg ht.1.le hp.le, (div_le_one hp).mpr ht.2.le⟩
  rw [div_mul_cancel₀ _ hp.ne', hsl, f.identity, hw, sub_zero, sub_zero] at hlt
  apply hs'.mpr
  have hlt' := (div_lt_iff₀ hp).mp hlt
  rw [zero_mul] at hlt'
  exact hlt'

/-- The flow carries the two entrance columns forward from the initial
velocity and the wall tangent. Only the absolute area matters. -/
theorem jacobian (u : Plane) (hu : u.2 ∈ Ioo (1:ℝ) 2) :
    |LinearMap.det (fderiv ℝ (Transit.entrance f.Φ c.ξ) u).toLinearMap| =
      GatePair.cut u.2 * GatePair.f u.2 := by
  obtain ⟨t,y⟩ := u
  change y ∈ Ioo (1:ℝ) 2 at hu
  have hy := inlet_sub hu
  have hξ := ((c.smooth.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt
    (by simp)).hasDerivAt
  have he := (d.regular f (t,y) hu).differentiableAt (by simp)
  have hsp : DifferentiableAt ℝ (f.Φ t) (c.ξ y) :=
    DifferentiableAt.comp (g := fun u : ℝ × Plane => f.Φ u.1 u.2)
      (f := fun z : Plane => (t,z)) (c.ξ y) (f.joint.differentiable (by simp) _)
      ((differentiableAt_const t).prodMk differentiableAt_id)
  let A := fderiv ℝ (f.Φ t) (c.ξ y)
  let B := fderiv ℝ (Transit.entrance f.Φ c.ξ) (t,y)
  have first : B (1,0) = A (f.Z (c.ξ y)) := by
    have h₁ := he.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (((hasDerivAt_id' (0:ℝ)).const_add t).prodMk (hasDerivAt_const 0 y)) (by simp)
    have h₂ := hsp.hasFDerivAt.comp_hasDerivAt_of_eq 0 (f.curve (c.ξ y) 0) (f.identity _).symm
    rw [f.identity] at h₂
    apply h₁.unique
    exact h₂.congr_of_eventuallyEq (Eventually.of_forall (fun s => f.group t s _))
  have second : B (0,1) = A (deriv c.ξ y) := by
    have h₁ := he.hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y t).prodMk (hasDerivAt_id' y))
    exact h₁.unique (hsp.hasFDerivAt.comp_hasDerivAt y hξ)
  have harea : LinearMap.det A.toLinearMap = 1 := f.area _ _
  obtain ⟨h₁,h₂,hneg⟩ := GatePair.inlet_flux y hu
  change |LinearMap.det B.toLinearMap| = GatePair.cut y * GatePair.f y
  rw [Transit.det_columns, first, second, Transit.area_image, harea, one_mul,
    area_chart c hy, f.agree _ (on_wall hy).1]
  have h := congrArg abs (d.normal_flux y hy)
  rw [abs_mul, abs_of_pos (c.rate_pos y), abs_of_neg hneg,h₁,h₂] at h
  rw [h]
  unfold GatePair.cut inletThreshold
  ring

/-- A smooth nonvanishing harmonic velocity with the specified flux
gives all data required for steady transport. -/
def steady : SteadyFlow c := by
  let f := Classical.choice (Extension.exists_extension d.dom.bounded.closure d.stream d.smooth)
  exact {
    Z := f.Z
    potential := d.potential
    Φ := f.Φ
    gradient := fun x hx => by rw [f.agree x hx]; exact d.grad x hx
    continuous := f.smooth.continuous.continuousOn
    nonzero := fun x hx => by rw [f.agree x hx]; exact d.nonzero x hx
    identity := f.identity
    group := f.group
    integral_curve := f.curve
    first_contact := d.first_contact f
    regular := fun u hu => (d.regular f u hu).continuousAt
    inward := d.inward f
    smooth := fun u hu => (d.regular f u hu.2.1).contDiffWithinAt
    jacobian := fun u hu => d.jacobian f u hu.2.1
  }

end PotentialData
end LocalizedBoundary
