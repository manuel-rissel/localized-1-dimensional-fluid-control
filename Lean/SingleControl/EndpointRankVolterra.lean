module
public import SingleControl.EndpointRankHeat
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! # Inversion of a time-dependent linearized flux

A square-integrable family of bounded operators acts by pointwise
multiplication on continuous vorticities. The linearized equation is
an existing Dirichlet heat problem with an integrable drift bound.
-/

@[expose] public noncomputable section
namespace SingleControl.EndpointRank
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ENNReal

variable {Ω Γ : Set Plane} {ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

abbrev Drift (Ω : Set Plane) (T : ℝ) :=
  Lp (Scalar Ω →L[ℝ] H Ω) 2 (volume.restrict (Icc (0:ℝ) T))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sampling a continuous path as a Bochner class, at either 2 or ∞. -/
def sample (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    C(Icc (0:ℝ) T,E) →L[ℝ] Lp E p τ :=
  (BoundedContinuousFunction.toLp p τ ℝ).comp
    ((BoundedContinuousFunction.compContinuousCLM E ℝ
      (⟨projIcc 0 T hT.le,continuous_projIcc⟩ : C(ℝ,Icc (0:ℝ) T))).comp
      (ContinuousMap.linearIsometryBoundedOfCompact _ _ ℝ).toContinuousLinearEquiv.toContinuousLinearMap)

theorem sample_ae (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : C(Icc (0:ℝ) T,E)) :
    ∀ᵐ t ∂τ, ∀ ht : t ∈ Icc (0:ℝ) T, sample hT p u t = u ⟨t,ht⟩ := by
  have he : ⇑(sample hT p u) =ᵐ[τ] (fun t => u (projIcc 0 T hT.le t)) :=
    BoundedContinuousFunction.coeFn_toLp p τ ℝ
      ((BoundedContinuousFunction.mkOfCompact u).compContinuous
        ⟨projIcc 0 T hT.le,continuous_projIcc⟩)
  filter_upwards [he] with t h
  intro ht
  rwa [projIcc_of_mem _ ht] at h

/-- Pointwise evaluation as a continuous bilinear map in time. -/
def act (hT : 0 < T) : Drift Ω T →L[ℝ] Curl Ω T →L[ℝ] Flux Ω T :=
  (((ContinuousLinearMap.apply ℝ (H Ω) (E := Scalar Ω)).holderL τ ⊤ 2 2).comp
    (sample hT ⊤)).flip

theorem act_ae (hT : 0 < T) (D : Drift Ω T) (u : Curl Ω T) :
    ∀ᵐ t ∂τ, ∀ ht : t ∈ Icc (0:ℝ) T, act hT D u t = D t (u ⟨t,ht⟩) := by
  let A := ContinuousLinearMap.apply ℝ (H Ω) (E := Scalar Ω)
  filter_upwards [A.coeFn_holder (r := 2) (sample hT ⊤ u) D,sample_ae hT ⊤ u] with t h h'
  intro ht
  exact h.trans (by rw [h' ht]; rfl)

/-- The homogeneous Volterra equation has zero kernel. No sign or
divergence condition is imposed on the time-dependent operator. -/
theorem zero_of_drift (hν : 0 < ν) (hT : 0 < T) {D : Drift Ω T}
    {F : Flux Ω T} {s : State Ω T} (hp : Heat ν 0 F s) (he : F = act hT D s.1) :
    F = 0 := by
  let q := fun t => ‖s.1 (projIcc 0 T hT.le t)‖^2
  let g := fun t => ν⁻¹ * ‖D t‖^2
  have hg : IntegrableOn g (Icc 0 T) := ((Lp.memLp D).integrable_norm_pow (by norm_num)).const_mul _
  have hq : Continuous q := (s.1.continuous.comp continuous_projIcc).norm.pow 2
  have hh (t : ℝ) (ht : t ∈ Icc 0 T) : q t ≤ 0 + ∫ r in (0:ℝ)..t, g r * q r := by
    rw [zero_add,intervalIntegral.integral_of_le ht.1,show q t = ‖s.1 ⟨t,ht⟩‖^2 by
      simp only [q,projIcc_of_mem hT.le ht]]
    refine (hp.causal hν ⟨t,ht⟩).trans ?_
    rw [← integral_const_mul]
    have hsub : Ioc (0:ℝ) t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hf : IntegrableOn (fun r => ν⁻¹ * ‖F r‖^2) (Icc 0 T) :=
      ((Lp.memLp F).integrable_norm_pow (by norm_num)).const_mul ν⁻¹
    refine integral_mono_ae (hf.mono_set hsub)
      ((hg.mul_continuousOn hq.continuousOn isCompact_Icc).mono_set hsub) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (act_ae hT D s.1),
      ae_restrict_mem measurableSet_Ioc] with r ha hr
    simp only [he,ha (hsub hr),g,q,projIcc_of_mem hT.le (hsub hr),mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((D r).le_opNorm _) 2)
      (inv_nonneg.mpr hν.le)
  have hz : s.1 = 0 := by
    apply ContinuousMap.ext
    intro t
    have h := gronwall_majorant hq.continuousOn hg
      (Eventually.of_forall fun r => mul_nonneg (inv_nonneg.mpr hν.le) (sq_nonneg _))
      hh t.val t.property
    simpa [q,projIcc_of_mem hT.le t.property] using h
  rw [he,hz,map_zero]

theorem readHeat_value {x : Scalar Ω} {J : ℝ → H Ω} (p : HeatPath ν T x J)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : (readHeat p).1 ⟨t,ht⟩ = p.z t := rfl

private theorem flux_identity (hT : 0 < T) (D : Drift Ω T) (W F : Flux Ω T)
    (s : State Ω T) (he : ∀ᵐ t ∂τ, ∀ h : t ∈ Icc (0:ℝ) T, F t = D t (s.1 ⟨t,h⟩) + W t) :
    F - act hT D s.1 = W := by
  apply sub_eq_iff_eq_add.mpr
  apply Lp.ext
  filter_upwards [he,act_ae hT D s.1,Lp.coeFn_add W (act hT D s.1),
    ae_restrict_mem measurableSet_Icc] with t h ha hw ht
  rw [h ht,hw,Pi.add_apply,ha ht,add_comm]

/-- Solvability with arbitrary inhomogeneous flux. -/
theorem drift_exists (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (D : Drift Ω T) (W : Flux Ω T) :
    ∃ (F : Flux Ω T) (s : State Ω T), Heat ν 0 F s ∧ F - act hT D s.1 = W := by
  obtain ⟨J,hJ,p,hp⟩ := dom.drift_heat hν hT W (Lp.memLp W) D (Lp.memLp D) 0
  refine ⟨hJ.toLp J, readHeat p, read_heat (F := hJ.toLp J) p hJ.coeFn_toLp,
    flux_identity hT D W _ _ ?_⟩
  filter_upwards [hJ.coeFn_toLp] with t ht
  intro hi
  rw [readHeat_value,ht,hp t hi]

def linearized (hT : 0 < T) (S : Flux Ω T →L[ℝ] State Ω T) (D : Drift Ω T) :
    Flux Ω T →L[ℝ] Flux Ω T :=
  ContinuousLinearMap.id ℝ _ - (act hT D).comp ((ContinuousLinearMap.fst ℝ _ _).comp S)

/-- The operator to be inverted at the base solution is bijective. -/
theorem linearized_bijective (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    {S : Flux Ω T →L[ℝ] State Ω T} (hS : ∀ F, Heat ν 0 F (S F)) (D : Drift Ω T) :
    Function.Bijective (linearized hT S D) := by
  constructor
  · intro F J h
    apply sub_eq_zero.mp
    have he := (map_sub (linearized hT S D) F J).trans (sub_eq_zero.mpr h)
    exact zero_of_drift hν hT (D := D) (hS (F-J)) (sub_eq_zero.mp he)
  · intro W
    obtain ⟨F,s,hf,he⟩ := drift_exists dom hν hT D W
    rw [hf.unique (hS F) hν] at he
    exact ⟨F,he⟩

end SingleControl.EndpointRank
