module

public import Planar.Periodic.Window
public import Planar.Periodic.Strong
public import ScalarForcing.Minimal
public import Planar.FixedMean.Control

/-!
# One fixed profile on the torus of period 2π

The chart need only embed the Euclidean disk. The control uses the two
rotations, the fixed-mean Euler returns and the simultaneous endpoint
argument. The final interval and observation map can be chosen after the
profile.
-/

@[expose] public noncomputable section
namespace SingleControl.Periodic

open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.SobolevObservations (forget)
open ControlFoundations.ActuatorFormula (A M H c d radius spin)
open Planar.Periodic

open Planar.ContinuousControls (EmbeddedProfile)
open Planar.Interior.Shifts (disk)

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1800000


/-- Closed Euclidean disk in the period-2π coordinates about the point z. -/
def Disk (z : Plane) (R : ℝ) : Set Torus :=
  (fun x : Plane => toTorus (z+x)) '' {x | radius x ≤ R}

/-- Equality in the chart and zero extension on the complement.
The two satellite centres are (a,0) and (a/2,√3 a/2). -/
def Formula (W : C(Torus, Plane)) (z : Plane) (a : ℝ) : Prop :=
  (∀ x : Plane, radius x ≤ 3*a → lift W (z+x) =
    A a x + (M a (c a) x + H a (d a) x)) ∧
  (∀ q ∉ Disk z (3*a), W q = 0)

theorem satellite (a : ℝ) :
    d a = (Real.cos (Real.pi/3) * a, Real.sin (Real.pi/3) * a) := by
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
  ext <;> simp only [d] <;> ring

theorem norm_le_radius (x : Plane) : ‖x‖ ≤ radius x := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)))
    (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _)))

theorem disk_closed (z : Plane) (R : ℝ) : IsClosed (Disk z R) := by
  have hc : IsCompact {x : Plane | radius x ≤ R} := by
    refine (isCompact_closedBall (0 : Plane) R).of_isClosed_subset
      (isClosed_le ?_ continuous_const) ?_
    · exact Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
    · intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_radius x).trans hx
  exact (hc.image ((PeriodGeometry.toTorus_continuous period).comp
    (continuous_const.add continuous_id))).isClosed

/-- The two satellites vanish well inside the outer cutoff radius. -/
theorem formula_outside {a : ℝ} (ha : 0 < a) {x : Plane}
    (hx : 5*a/2 ≤ radius x) : A a x + (M a (c a) x + H a (d a) x) = 0 := by
  have left : (5*a/2)^2 ≤ x.1^2 + x.2^2 := by
    rw [← Real.sq_sqrt (show 0 ≤ x.1^2 + x.2^2 by positivity)]
    exact pow_le_pow_left₀ (by positivity) hx 2
  have far (z : Plane) (hz : z.1^2 + z.2^2 = a^2) : a ≤ radius (x-z) := by
    apply Real.le_sqrt_of_sq_le
    simp only [Prod.fst_sub, Prod.snd_sub]
    nlinarith [sq_nonneg (x.1-2*z.1), sq_nonneg (x.2-2*z.2)]
  have hM := far (c a) (by simp [c])
  have hH := far (d a) (by
    simp only [d, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring)
  have hh : 1 - radius (x - d a)^2 / (a/1000)^2 ≤ 0 := by
    apply sub_nonpos.mpr
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  simp [A, M, H, RadialCutoffs.χ_zero hx,
    RadialCutoffs.χ_zero (show a/10 ≤ radius (x-c a) by linarith),
    Cutoff.theta_zero hh, spin]

theorem Formula.support {W : C(Torus, Plane)} {z : Plane} {a : ℝ}
    (hw : Formula W z a) (ha : 0 < a) : tsupport W ⊆ Disk z (5*a/2) := by
  apply closure_minimal _ (disk_closed _ _)
  intro q hq
  have hq' : W q ≠ 0 := hq
  obtain ⟨x,hx,rfl⟩ := show q ∈ Disk z (3*a) from by
    by_contra h
    exact hq' (hw.2 q h)
  refine ⟨x, ?_, rfl⟩
  change radius x ≤ 5*a/2
  by_contra! h
  exact hq' ((hw.1 x hx).trans (formula_outside ha h.le))


/-- Agreement of the three translated radial fields with the physical
field also used in the bounded-domain argument. -/
theorem raw_eq {a : ℝ} (ha : 0 < a) (z x : Plane) :
    Planar.Profile.raw a z (z+x) = A a x + (M a (c a) x + H a (d a) x) := by
  simp only [Planar.Profile.raw, Planar.Profile.atCentre, ← sub_eq_add_neg,
    add_sub_cancel_left, add_sub_add_left_eq_sub, Planar.Profile.spin, Planar.Profile.coreCut,
    Planar.Profile.sq, Planar.Profile.c, Planar.Profile.p, A, M, H, c, d, spin, radius,
    Cutoff.seedCoefficient_formula (by positivity : 0 < a/1000),
    Real.sq_sqrt (by positivity : 0 ≤ (x - (a/2, a*Real.sqrt 3/2)).1^2 +
      (x - (a/2, a*Real.sqrt 3/2)).2^2)]

theorem mem_disk_iff {a : ℝ} (ha : 0 < a) (z x : Plane) :
    x ∈ disk z (3*a) ↔ radius (x-z) < 3*a :=
  (Real.sqrt_lt (by positivity : 0 ≤ (x-z).1^2 + (x-z).2^2) (by positivity)).symm

theorem formula_of_embedded {W : C(Torus, Plane)} {z : Plane} {a : ℝ}
    (ha : 0 < a) (hi : InjOn toTorus {x : Plane | radius (x-z) ≤ 3*a})
    (hW : EmbeddedProfile z a W) : Formula W z a := by
  have hs (q : Torus) (hq : W q ≠ 0) : ∃ x : Plane, radius (x-z) < 3*a ∧ toTorus x = q := by
    obtain ⟨x,hx,he⟩ := hW.support (subset_tsupport _ hq)
    exact ⟨x,(mem_disk_iff ha z x).mp hx,he⟩
  constructor
  · intro x hx
    rcases hx.eq_or_lt with h | h
    · rw [formula_outside ha (by linarith)]
      by_contra hh
      obtain ⟨y,hy,he⟩ := hs _ hh
      have he' : y = z+x := hi hy.le (by
        change radius (z+x-z) ≤ 3*a
        rwa [add_sub_cancel_left]) he
      rw [he',add_sub_cancel_left] at hy
      exact h.not_lt hy
    · exact (hW.formula ((mem_disk_iff ha z (z+x)).mpr (by rwa [add_sub_cancel_left]))).trans
        (raw_eq ha z x)
  · intro q hq
    by_contra h
    obtain ⟨x,hx,he⟩ := hs q h
    exact hq ⟨x-z,hx.le,by simpa only [add_sub_cancel] using he⟩

/-- The normalized torus has an injective open disk whenever the
physical chart contains the closed Euclidean disk of radius 3a. -/
theorem flat_of_chart {z : Plane} {a : ℝ} (ha : 0 < a)
    (hi : InjOn toTorus {x : Plane | radius (x-z) ≤ 3*a}) :
    Planar.TorusCriterion.Flat (disk (period⁻¹ • z) (3*(a/period))) := by
  have hmem (x : Plane) (hx : x ∈ disk (period⁻¹ • z) (3*(a/period))) :
      radius (period • x-z) ≤ 3*a := by
    have h := (mem_disk_iff (div_pos ha period_pos) _ _).mp hx
    have h' := mul_lt_mul_of_pos_left h period_pos
    rw [← ActuatorFormula.radius_scale,smul_sub,smul_inv_smul₀ period_pos.ne',
      mul_left_comm, mul_div_cancel₀ a period_pos.ne'] at h'
    exact h'.le
  refine ⟨Planar.Interior.Shifts.disk_open _ _, ?_⟩
  intro x hx y hy he
  have h := congrArg (PeriodGeometry.torusScale period_pos) he
  rw [PeriodGeometry.torusScale_toTorus,PeriodGeometry.torusScale_toTorus] at h
  exact smul_right_injective _ period_pos.ne' (hi (hmem x hx) (hmem y hy) h)

theorem Formula.unique {W W' : C(Torus, Plane)} {z : Plane} {a : ℝ}
    (hw : Formula W z a) (hw' : Formula W' z a) : W = W' := by
  ext1 q
  by_cases hq : q ∈ Disk z (3*a)
  · obtain ⟨x,hx,rfl⟩ := hq
    exact (hw.1 x hx).trans (hw'.1 x hx).symm
  · rw [hw.2 q hq, hw'.2 q hq]


/-- Energy solution, uniqueness, regularity after any positive delay at
the precise order m = max(1,r), and normalized pressure in the tested
momentum equation. The pressure is unique a.e. for each smooth test. -/
def StrongSolution (ν T : ℝ) (r : ℕ) (x : L2) (h u : ℝ → L2) : Prop :=
  Solution ν T x h u ∧
  (∀ w, Solution ν T x h w → EqOn u w (Icc 0 T)) ∧
  DelayedBounds.Regular (max 1 r) T u ∧
  ∃ p : ℝ → AdjointScalar.scalars →ₗ[ℝ] ℝ, MomentumPressure.FullMomentum ν T u h p ∧
    ∀ p', MomentumPressure.FullMomentum ν T u h p' →
      ∀ q, (fun t => p t q) =ᵐ[volume.restrict (Icc 0 T)] (fun t => p' t q)

theorem strong_solution {W : C(Torus, Plane)} {ν T : ℝ} {r : ℕ} {x : L2}
    {f u : ℝ → L2} {α : ℝ → ℝ} (hν : 0 < ν) (hT : 0 < T)
    (hf : MemL2Hs (max 1 r - 1) T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (hW : IsSmooth W) (ha : Continuous α)
    (hu : Solution ν T x (fun t => f t + α t • toL2 W) u) :
    StrongSolution ν T r x (fun t => f t + α t • toL2 W) u := by
  by_cases h : 2 ≤ r
  · have he : max 2 r = max 1 r := by omega
    have hf' : PrescribedForce r T f := ⟨by rwa [he], hr⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ScalarForcing.full_solution hν hT
      (EnergyComparison.prescribed_add_profile hf' hW ha) hu
    rw [he] at h₃
    exact ⟨h₁,h₂,h₃,h₄⟩
  · have he : max 1 r = 1 := by omega
    rw [he] at hf
    obtain ⟨ht,ht'⟩ := energy_add_profile hf hr W ha
    unfold StrongSolution
    rw [he]
    exact ⟨hu,order_one_full hν hT ht ht' hu⟩

/-- The constant velocity tests give the entire prescribed mean path,
including when the prescribed force has nonzero divergence. -/
theorem controlled_mean {W : C(Torus, Plane)} {ν T : ℝ} {m : ℕ} {x : L2}
    {f u : ℝ → L2} {α : ℝ → ℝ} (hx : Velocity x)
    (hf : MemL2Hs m T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (hW : mean (toL2 W) = 0)
    (hu : Solution ν T x (fun t => f t + α t • toL2 W) u)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    mean (u t) = mean x + ∫ s in (0 : ℝ)..t, mean (f s) := by
  have hmean (s : ℝ) : mean (f s + α s • toL2 W) = mean (f s) := by
    rw [← ForcedMean.meanCLM_apply, map_add, map_smul, ForcedMean.meanCLM_apply,
      ForcedMean.meanCLM_apply, hW, smul_zero, add_zero]
  funext i
  have hi : (∫ s in (0 : ℝ)..t, mean (f s)) i =
      (((∫ s in (0 : ℝ)..t, (mean (f s) i).re) : ℝ) : ℂ) := by
    let e : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hInt := (ForcedMean.integrable_mean hf).mono_set hsub
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      ← integral_complex_ofReal]
    refine (e.integral_comp_comm hInt).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hr] with s hs
    exact (ForcedMean.real_mean hs i).symm
  have htest := Momentum.solution_constant_test_balance hu (direction i) t ht
  simp only [Momentum.pairing_coordinate,hmean] at htest
  rw [Pi.add_apply, hi, ← ForcedMean.real_mean (hu.solenoidal t ht).1 i, htest,
    Complex.ofReal_add, ForcedMean.real_mean hx.1 i]

/-- A single scalar is used for the full prescribed drive, arbitrary
Sobolev observations (including the empty family), and any final window. -/
def Controls (W : C(Torus, Plane)) : Prop :=
  ∀ ν T b ε : ℝ, 0 < ν → 0 ≤ b → b < T → 0 < ε → ∀ r k : ℕ,
  ∀ f : ℝ → L2, MemL2Hs (max 1 r - 1) T f →
    (∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) →
  ∀ x : L2, Velocity x → ∀ v : V r,
    mean (forget r v.val) = mean x + (∫ t in (0:ℝ)..T, mean (f t)) →
  ∀ L : V r →L[ℝ] (Fin k → ℝ),
    ∃ α : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) α ∧ HasCompactSupport α ∧
      tsupport α ⊆ Ioo b T ∧
      ∃ u : ℝ → L2, StrongSolution ν T r x (fun t => f t + α t • toL2 W) u ∧
        (∀ t ∈ Icc 0 T, mean (u t) = mean x + ∫ s in (0:ℝ)..t, mean (f s)) ∧
        ∃ y : V r, forget r y.val = u T ∧
          hsNorm r (u T - forget r v.val) < ε ∧ L y = L v

theorem controls_of_windows {W : C(Torus, Plane)} (hW : IsSmooth W)
    (hmW : mean (toL2 W) = 0) (hw : FinalWindows W) : Controls W := by
  intro ν T b ε hν hb hT hε r k f hf hr x hx v hm L
  let L' : V r →L[ℝ] (Fin (k+1) → ℝ) :=
    ContinuousLinearMap.pi (Fin.cases 0 fun i =>
      (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).comp L)
  obtain ⟨α,hα,hk,ht,u,hu,hend⟩ :=
    hw ν T b ε hν hb hT hε r (k+1) (by omega) f hf hr x hx v hm L'
  obtain ⟨y,hy,he,hLy⟩ := hend
  refine ⟨α,hα,hk,ht,u,strong_solution hν (hb.trans_lt hT) hf hr hW hα.continuous hu,
    controlled_mean hx hf hr hmW hu,y,hy,he,?_⟩
  funext i
  simpa [L',ContinuousLinearMap.pi_apply] using congrFun hLy (Fin.succ i)


/-- The periodic theorem for any prescribed embedded chart. The proof
selects the exact same scalar field for all admissible PDE data. -/
theorem theorem_2_3 {z : Plane} {a : ℝ} (ha : 0 < a)
    (hi : InjOn toTorus {x : Plane | radius (x-z) ≤ 3*a})
    {ω : Set Torus} (hω : Disk z (3*a) ⊆ ω) :
    ∃ W : C(Torus, Plane), Formula W z a ∧ tsupport W ⊆ ω ∧
      EmbeddedProfile z a W ∧ Controls W := by
  have ho := flat_of_chart ha hi
  have ho' : InjOn toTorus (disk z (3*a)) :=
    hi.mono fun x hx => ((mem_disk_iff ha z x).mp hx).le
  let W := ScalarForcing.field (period⁻¹ • z) (div_pos ha period_pos)
  have hw : EmbeddedProfile z a W := (Planar.ContinuousControls.theorem_2_3_physical ha ho').1
  have hf := formula_of_embedded ha hi hw
  have hm : mean (toL2 W) = 0 := by
    funext i
    rw [Momentum.mean_toL2, hw.mean_zero]
    fin_cases i <;> simp [component]
  refine ⟨W,hf,?_,hw,controls_of_windows hw.smooth hm
    (Planar.FixedMean.theorem_2_3_embedded (div_pos ha period_pos) ho).windows⟩
  refine (hf.support ha).trans (Subset.trans ?_ hω)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,(show radius x ≤ 5*a/2 from hx).trans (by linarith),rfl⟩

/-- No freedom is required to change the given profile. -/
theorem fixed_profile {W : C(Torus, Plane)} {z : Plane} {a : ℝ} (ha : 0 < a)
    (hi : InjOn toTorus {x : Plane | radius (x-z) ≤ 3*a}) (hw : Formula W z a) :
    EmbeddedProfile z a W ∧ Controls W := by
  obtain ⟨W',hf,_,hW',hc⟩ := theorem_2_3 ha hi (Subset.refl _)
  rw [hw.unique hf]
  exact ⟨hW',hc⟩

theorem exists_disk {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ z : Plane, ∃ a : ℝ, 0 < a ∧ InjOn toTorus {x : Plane | radius (x-z) ≤ 3*a} ∧
      Disk z (3*a) ⊆ ω := by
  let σ := PeriodGeometry.torusScale period_pos
  have hopen : IsOpen (σ ⁻¹' ω) := hω.preimage σ.continuous
  have hn : (σ ⁻¹' ω).Nonempty := by
    obtain ⟨p,hp⟩ := hne
    exact ⟨σ.symm p,by simpa only [mem_preimage,σ.apply_symm_apply] using hp⟩
  obtain ⟨z,a,ha,hs,hl⟩ := ControlRegionGeometry.exists_localized_scale hopen hn
  have hp := period_pos
  have hb (x : Plane) (hx : radius (x-period • z) ≤ 3*(period*a)) :
      ‖period⁻¹ • x - z‖ ≤ 3*a := by
    have h := (norm_le_radius _).trans hx
    apply le_of_mul_le_mul_left _ hp
    have he : ‖period • (period⁻¹ • x-z)‖ = period * ‖period⁻¹ • x-z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    rw [← he, smul_sub, smul_inv_smul₀ hp.ne']
    linarith
  refine ⟨period • z,period*a,mul_pos hp ha,?_,?_⟩
  · intro x hx y hy he
    have h : LocalTorusForcing.toTorus (period⁻¹ • x) =
        LocalTorusForcing.toTorus (period⁻¹ • y) := by
      apply σ.injective
      simp only [σ,PeriodGeometry.torusScale_toTorus,smul_inv_smul₀ hp.ne']
      exact he
    obtain ⟨n,hn⟩ := (PuncturedTorus.toTorus_eq_iff_mem_poles _ _).mp h
    have hd : ‖period⁻¹ • x - period⁻¹ • y‖ < 1 := by
      have h := norm_sub_le (period⁻¹ • x-z) (period⁻¹ • y-z)
      rw [sub_sub_sub_cancel_right] at h
      linarith [hb x hx,hb y hy]
    have h₀ : n = 0 := Periodization.shift_index_zero_of_norm_lt zero_lt_one n (by
      rw [← hn,add_sub_cancel_left] at hd
      exact hd)
    apply smul_right_injective _ (inv_ne_zero hp.ne')
    simpa only [h₀,show Periodization.shift 1 0 = 0 by simp [Periodization.shift],add_zero]
      using hn.symm
  · rintro _ ⟨x,hx,rfl⟩
    have h : LocalTorusForcing.toTorus (period⁻¹ • (period • z+x)) ∈
        ControlRegionGeometry.localizationSet z a := by
      refine ⟨_,?_,rfl⟩
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact (hb _ (by rwa [add_sub_cancel_left])).trans (by linarith)
    have ht := hl h
    rw [mem_preimage, PeriodGeometry.torusScale_toTorus, smul_inv_smul₀ hp.ne'] at ht
    exact ht

theorem open_region {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ z : Plane, ∃ a : ℝ, 0 < a ∧ InjOn toTorus {x : Plane | radius (x-z) ≤ 3*a} ∧
      Disk z (3*a) ⊆ ω ∧ ∃ W : C(Torus, Plane), Formula W z a ∧ tsupport W ⊆ ω ∧
        EmbeddedProfile z a W ∧ Controls W := by
  obtain ⟨z,a,ha,hi,hd⟩ := exists_disk hω hne
  exact ⟨z,a,ha,hi,hd,theorem_2_3 ha hi hd⟩


/-- Prescribe the whole L² orthogonal projection onto any finite
dimensional subspace at the same time as the Hʳ approximation. The
projection space can have dimension zero. -/
theorem Controls.projection {W : C(Torus, Plane)} (hc : Controls W)
    {ν T b ε : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (hT : b < T) (hε : 0 < ε)
    {r : ℕ} {f : ℝ → L2} (hf : MemL2Hs (max 1 r - 1) T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    {x : L2} (hx : Velocity x) (v : V r)
    (hm : mean (forget r v.val) = mean x + (∫ t in (0:ℝ)..T, mean (f t)))
    (E : Submodule ℝ L2) [FiniteDimensional ℝ E] :
    ∃ α : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) α ∧ HasCompactSupport α ∧
      tsupport α ⊆ Ioo b T ∧
      ∃ u : ℝ → L2, StrongSolution ν T r x (fun t => f t + α t • toL2 W) u ∧
        Terminal r ε E (u T) (forget r v.val) := by
  let L := ((PhysicalObservations.P E).comp (forget r)).domRestrict (V r)
  obtain ⟨α,ha,hk,hs,u,hu,_,y,hy,he,hL⟩ :=
    hc ν T b ε hν hb hT hε r _ f hf hr x hx v hm L
  refine ⟨α,ha,hk,hs,u,hu,?_,?_,he,?_⟩
  · rw [← hy]
    exact SobolevNorm.memHs r y.val
  · rw [← hy,← map_sub]
    exact SobolevNorm.memHs r (y.val - v.val)
  · rw [← hy,PhysicalObservations.sameProjection_iff]
    exact hL

theorem rest_data (T : ℝ) :
    Velocity 0 ∧ mean 0 = 0 ∧ MemL2Hs 0 T 0 ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal ((0 : ℝ → L2) t)) := by
  have hv := ((mem_V_iff 0 0).mp ⟨0,map_zero (forget 0)⟩).1
  refine ⟨hv, ?_, ⟨aestronglyMeasurable_const, Filter.Eventually.of_forall
    (fun _ => SobolevNorm.memHs_zero _), integrable_const (hsNorm 0 0 ^ 2)⟩,
    Filter.Eventually.of_forall (fun _ => hv.1)⟩
  rw [← ForcedMean.meanCLM_apply, map_zero]

/-- Agrachev's fixed-mean projection problem, with the additional
terminal H¹ estimate and control supported in the chosen final interval. -/
theorem Controls.agrachev {W : C(Torus, Plane)} (hc : Controls W)
    {ν T b ε : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (hT : b < T) (hε : 0 < ε)
    {x : L2} (hx : Velocity x) (v : V 1) (hm : mean (forget 1 v.val) = mean x)
    (E : Submodule ℝ L2) [FiniteDimensional ℝ E] :
    ∃ α : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) α ∧ HasCompactSupport α ∧
      tsupport α ⊆ Ioo b T ∧
      ∃ u : ℝ → L2, StrongSolution ν T 1 x (fun t => α t • toL2 W) u ∧
        Terminal 1 ε E (u T) (forget 1 v.val) := by
  obtain ⟨_,hz,hf,hr⟩ := rest_data T
  obtain ⟨α,ha,hk,hs,u,hu,ht⟩ := hc.projection (r := 1) (f := 0) hν hb hT hε hf hr hx v
    (by simp only [Pi.zero_apply,hz,intervalIntegral.integral_zero,add_zero,hm]) E
  refine ⟨α,ha,hk,hs,u,?_,ht⟩
  simpa only [Pi.zero_apply, zero_add] using hu


/-- Count scalar inputs for the full fixed-mean observation problem,
with arbitrary forcing at the order required in §2.3 and arbitrary k ≥ 1. -/
def Achievable (ω : Set Torus) (n : ℕ) : Prop :=
  ∃ G : Fin n → C(Torus, Plane),
    (∀ i, IsSmooth (G i) ∧ tsupport (G i) ⊆ ω ∧ HasCompactSupport (G i) ∧
      (∀ x, divergence (lift (G i)) x = 0) ∧ (∫ q, G i q ∂haar) = 0) ∧
    Planar.FiniteControls.Controls G

theorem one_input {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    Achievable ω 1 := by
  obtain ⟨z,a,_,_,_,W,_,hs,hw,hc⟩ := open_region hω hne
  refine ⟨fun _ => W,fun _ => ⟨hw.smooth,hs,hw.compact,hw.solenoidal,hw.mean_zero⟩,?_⟩
  intro ν T ε hν hT hε r k _ f hf hr x hx v hm L
  obtain ⟨α,ha,hk,ht,u,hu,_,hy⟩ := hc ν T 0 ε hν le_rfl hT hε r k f hf hr x hx v hm L
  refine ⟨fun _ => α,fun _ => ⟨ha,hk,ht⟩,u,?_,hy⟩
  have htotal : Planar.FiniteControls.total f (fun _ : Fin 1 => W) (fun _ => α) =
      (fun t => f t + α t • toL2 W) := by
    funext t
    simp [Planar.FiniteControls.total]
  rw [htotal]
  exact hu.1

/-- With zero input, take the nonzero localized profile itself as a
mean-compatible target and start at rest. -/
theorem no_input {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ¬ Achievable ω 0 := by
  rintro ⟨G,_,hc⟩
  obtain ⟨_,_,_,_,_,W,_,_,hw,_⟩ := open_region hω hne
  have hv := SmoothTargetReduction.smooth_velocity hw.smooth hw.solenoidal
  obtain ⟨v,hv'⟩ := (mem_V_iff 0 _).mpr ⟨hv,SobolevNorm.memHs_zero _⟩
  have hpos : 0 < ordinaryL2Norm (toL2 W) :=
    mul_pos period_pos (norm_pos_iff.mpr hw.nonzero)
  have hm : mean (toL2 W) = 0 := by
    funext i
    rw [Momentum.mean_toL2, hw.mean_zero]
    fin_cases i <;> simp [component]
  obtain ⟨hx,hz,hf,hr⟩ := rest_data 1
  obtain ⟨α,_,u,hu,_,_,he,_⟩ := hc 1 1 _ one_pos one_pos hpos 0 1 le_rfl 0 hf hr 0 hx v
    (by simp only [hv',Pi.zero_apply,hz,hm,intervalIntegral.integral_zero,add_zero]) 0
  have htotal : Planar.FiniteControls.total 0 G α = 0 := by
    funext t
    simp [Planar.FiniteControls.total]
  rw [htotal] at hu
  have hrest := ScalarForcing.rest_of_zero_input zero_le_one hu
    (right_mem_Icc.mpr zero_le_one)
  rw [hrest,hv',zero_sub,SobolevNorm.hsNorm_zero,ordinaryL2Norm,norm_neg] at he
  exact lt_irrefl _ he

theorem optimal {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    IsLeast {n : ℕ | Achievable ω n} 1 := by
  refine ⟨one_input hω hne,?_⟩
  intro n hn
  exact Nat.one_le_iff_ne_zero.mpr fun h => no_input hω hne (h ▸ (show Achievable ω n from hn))

end SingleControl.Periodic
