module
public import Boundary.DriftSolve
public import Boundary.CurlMultiplier
public import Boundary.FastFlux
public import Mathlib.Analysis.Normed.Operator.Banach

/-! # The Dirichlet heat solver as a linear operator on fluxes -/

@[expose] public noncomputable section
namespace SingleControl.EndpointRank
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ} {x y : Scalar Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

abbrev Flux (Ω : Set Plane) (T : ℝ) := Lp (H Ω) 2 (volume.restrict (Icc (0:ℝ) T))
abbrev Curl (Ω : Set Plane) (T : ℝ) := C(Icc (0:ℝ) T, Scalar Ω)
abbrev State (Ω : Set Plane) (T : ℝ) := Curl Ω T × Flux Ω T

variable {F J : Flux Ω T} {s r : State Ω T} {f g : ℝ → H Ω}

/-- Retain the continuous path and the full L² gradient. -/
def readHeat (p : HeatPath ν T x f) : State Ω T :=
  (⟨fun t => p.z t,continuousOn_iff_continuous_domRestrict.mp p.continuous⟩,
    p.dissipation.toLp p.G)

/-- Weak heat equation, with equivalence classes for the load and gradient. -/
def Heat (ν : ℝ) (x : Scalar Ω) (F : Flux Ω T) (s : State Ω T) : Prop :=
  ∃ p : HeatPath ν T x (⇑F), readHeat p = s

theorem read_heat (p : HeatPath ν T x f) (hf : ⇑F =ᵐ[τ] f) :
    Heat ν x F (readHeat p) := by
  exact ⟨{ p with equation := p.equation.congr_flux (hf.symm.sub .rfl) }, rfl⟩

theorem Heat.gradient (h : Heat ν x F s) :
    ∀ᵐ t ∂τ, ∀ ht : t ∈ Icc (0:ℝ) T, DirichletGraph (s.1 ⟨t,ht⟩) (s.2 t) := by
  obtain ⟨p,rfl⟩ := h
  filter_upwards [p.gradient,p.dissipation.coeFn_toLp] with t hg he
  intro ht
  change DirichletGraph (p.z t) ((p.dissipation.toLp p.G) t)
  rwa [he]

theorem Heat.unique (hp : Heat ν x F s) (hq : Heat ν x F r) (hν : 0 < ν) : s = r := by
  have he : s.1 = r.1 := by
    obtain ⟨p,rfl⟩ := hp
    obtain ⟨q,rfl⟩ := hq
    apply ContinuousMap.ext
    intro t
    have hd := p.difference q hν (Lp.memLp F) (Lp.memLp F) _ t.property
    change p.z t = q.z t
    simpa [sub_eq_zero] using hd
  refine Prod.ext he (Lp.ext ?_)
  filter_upwards [hp.gradient,hq.gradient,ae_restrict_mem measurableSet_Icc] with t hs hr ht
  have hg := (hs ht).sub (hr ht)
  rw [he,sub_self] at hg
  exact sub_eq_zero.mp hg.zero_gradient

theorem Heat.sub (hp : Heat ν x F s) (hq : Heat ν y J r) :
    Heat ν (x-y) (F-J) (s-r) := by
  obtain ⟨p,rfl⟩ := hp
  obtain ⟨q,rfl⟩ := hq
  have he := p.equation.sub q.equation
    ((Lp.memLp F).sub (p.dissipation.const_smul ν))
    ((Lp.memLp J).sub (q.dissipation.const_smul ν))
  let u : HeatPath ν T (x-y) (⇑F - ⇑J) := {
    z := p.z - q.z
    G := p.G - q.G
    initial := by rw [Pi.sub_apply,p.initial,q.initial]
    continuous := p.continuous.sub q.continuous
    gradient := by filter_upwards [p.gradient,q.gradient] with t hv hw using hv.sub hw
    dissipation := p.dissipation.sub q.dissipation
    equation := he.congr_flux (Eventually.of_forall fun t => by
      simp only [Pi.sub_apply,smul_sub]
      abel) }
  have hu := read_heat u (Lp.coeFn_sub F J)
  have hid : readHeat u = readHeat p - readHeat q := by
    refine Prod.ext rfl (Lp.ext ?_)
    exact u.dissipation.coeFn_toLp.trans ((p.dissipation.coeFn_toLp.symm.sub
      q.dissipation.coeFn_toLp.symm).trans (Lp.coeFn_sub _ _).symm)
  rwa [hid] at hu

theorem Heat.smul (hp : Heat ν x F s) (c : ℝ) : Heat ν (c • x) (c • F) (c • s) := by
  obtain ⟨p,rfl⟩ := hp
  let u : HeatPath ν T (c • x) (c • ⇑F) := {
    z := c • p.z
    G := c • p.G
    initial := by rw [Pi.smul_apply,p.initial]
    continuous := p.continuous.const_smul c
    gradient := by
      filter_upwards [p.gradient] with t ht
      obtain ⟨q,hq,hg⟩ := ht
      exact ⟨fun n => c • q n,hq.const_smul c,(hg.const_smul c).congr
        (fun n => (map_smul _ _ _).symm)⟩
    dissipation := p.dissipation.const_smul c
    equation := (p.equation.smul c).congr_flux (Eventually.of_forall fun t => by
      simp only [Pi.smul_apply,smul_sub,smul_comm ν c]) }
  have hu := read_heat u (Lp.coeFn_smul c F)
  have hid : readHeat u = c • readHeat p := by
    refine Prod.ext rfl (Lp.ext ?_)
    exact u.dissipation.coeFn_toLp.trans ((p.dissipation.coeFn_toLp.symm.const_smul c).trans
      (Lp.coeFn_smul c _).symm)
  rwa [hid] at hu

theorem Heat.add (hp : Heat ν x F s) (hq : Heat ν y J r) : Heat ν (x+y) (F+J) (s+r) := by
  simpa using hp.sub (hq.smul (-1))

/-- Pairing the flux against the gradient gives the exact energy
identity directly in the two Bochner L² classes. -/
theorem Heat.energy (hp : Heat ν x F s) (hT : 0 < T) :
    ‖s.1 ⟨T,right_mem_Icc.mpr hT.le⟩‖^2 - ‖x‖^2 = 2 * ⟪s.2,F - ν • s.2⟫_ℝ := by
  obtain ⟨p,rfl⟩ := hp
  have he := p.equation.chain p.continuous ((Lp.memLp F).sub (p.dissipation.const_smul ν))
    p.dissipation p.gradient (right_mem_Icc.mpr hT.le)
  rw [p.initial,intervalIntegral.integral_of_le hT.le,← integral_Icc_eq_integral_Ioc] at he
  rw [L2.inner_def]
  refine he.trans (congrArg (fun z : ℝ => 2 * z) (integral_congr_ae ?_))
  have hg : ⇑(readHeat p).2 =ᵐ[τ] p.G := p.dissipation.coeFn_toLp
  filter_upwards [hg,Lp.coeFn_smul ν (readHeat p).2,Lp.coeFn_sub F (ν • (readHeat p).2)]
    with t hh h₁ h₂
  rw [h₂, Pi.sub_apply,h₁,Pi.smul_apply,hh]

theorem Heat.gradient_bound (hp : Heat ν 0 F s) (hν : 0 < ν) (hT : 0 < T) :
    ‖s.2‖ ≤ ν⁻¹ * ‖F‖ := by
  have he := hp.energy hT
  rw [norm_zero,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at he
  have hh : ν * ‖s.2‖^2 ≤ ‖s.2‖ * ‖F‖ :=
    le_trans (by nlinarith only [he,sq_nonneg ‖s.1 ⟨T,right_mem_Icc.mpr hT.le⟩‖])
      ((le_abs_self _).trans (abs_real_inner_le_norm s.2 F))
  rcases (norm_nonneg s.2).eq_or_lt with hu|hu
  · rw [← hu]
    positivity
  rw [le_inv_mul_iff₀ hν]
  apply (mul_le_mul_iff_right₀ hu).mp
  exact (le_of_eq (by ring)).trans hh

/-- Causal L² estimate on the zero-initial heat flow. -/
theorem Heat.causal (hp : Heat ν 0 F s) (hν : 0 < ν) (t : Icc (0:ℝ) T) :
    ‖s.1 t‖^2 ≤ ν⁻¹ * ∫ r in Ioc (0:ℝ) t.val, ‖F r‖^2 := by
  obtain ⟨p,rfl⟩ := hp
  let q : HeatPath ν T (0 : Scalar Ω) 0 := {
    z := 0
    G := 0
    initial := rfl
    continuous := continuousOn_const
    gradient := Eventually.of_forall fun _ =>
      ⟨fun _ => 0,tendsto_const_nhds,by simp⟩
    dissipation := MemLp.zero
    equation := by intro w r _; simp }
  have hh := p.difference q hν (Lp.memLp F) MemLp.zero t.val t.property
  change ‖p.z t‖^2 ≤ _
  simpa [q] using hh

theorem Heat.state_bound (hp : Heat ν 0 F s) (hν : 0 < ν) (hT : 0 < T) :
    ‖s‖ ≤ max (Real.sqrt ν⁻¹) ν⁻¹ * ‖F‖ := by
  rw [Prod.norm_def, max_mul_of_nonneg _ _ (norm_nonneg _)]
  refine max_le_max ?_ (hp.gradient_bound hν hT)
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hν.le), Lp.norm_sq_eq_integral_norm_sq F]
  refine (hp.causal hν t).trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hν.le))
  exact setIntegral_mono_set (Lp.memLp F |>.integrable_norm_pow (by norm_num))
    (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.property.2)))

/-- Bounded linear heat solution operator acting on flux increments. -/
theorem heat_solver (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T) :
    ∃ S : Flux Ω T →L[ℝ] State Ω T, ∀ F, Heat ν 0 F (S F) := by
  have hi (F : Flux Ω T) : ∃ s, Heat ν 0 F s := by
    obtain ⟨p⟩ := dom.heat hν hT 0 F (Lp.memLp F)
    exact ⟨readHeat p,p,rfl⟩
  choose u hu using hi
  let S : Flux Ω T →ₗ[ℝ] State Ω T := {
    toFun := u
    map_add' := fun f g => (hu _).unique (by simpa using (hu f).add (hu g)) hν
    map_smul' := fun c f => (hu _).unique (by simpa using (hu f).smul c) hν }
  exact ⟨S.mkContinuous _ (fun f => (hu f).state_bound hν hT), hu⟩

end SingleControl.EndpointRank
