module
public import Boundary.ForcedDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The energy equation with time-dependent dual data

The boundary pairing acts in the dual of the tangent velocity space.
A second term may be linear in the unknown vorticity with bounded
multipliers. Only the latter term acts on the energy norm of each test.
-/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 340000

abbrev time (T : ℝ) : Measure ℝ := volume.restrict (Icc 0 T)
abbrev V (Ω : Set Plane) (T : ℝ) := Lp (X Ω) 2 (time T)
abbrev Load (Ω : Set Plane) (T : ℝ) := Lp (X Ω →L[ℝ] ℝ) 2 (time T)

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

/-- Pointwise bound for the term involving the prescribed drift.
The first factor is the strong norm and the second is the energy norm. -/
def Bounded (B : V Ω T →L[ℝ] Load Ω T) (M : ℝ) : Prop :=
  ∀ w, ∀ᵐ t ∂time T, ∀ z : X Ω, |B w t z| ≤ M * ‖w t‖ * ‖val Ω z‖

def rhs (l : VelocityInterpolation Ω K) (ν : ℝ) (w : V Ω T) (F : Load Ω T) :=
  velocityRHS l ν 0 w + (⇑F : ℝ → X Ω →L[ℝ] ℝ)

/-- The integrated variational equation in the full physical test space.
The load here already includes all terms linear in the tests. -/
structure Path (l : VelocityInterpolation Ω K) (ν : ℝ) (x : H Ω)
    (w : V Ω T) (F : Load Ω T) (U : ℝ → H Ω) : Prop where
  continuous : ContinuousOn U (Icc 0 T)
  initial : U 0 = x
  tangent : ∀ t ∈ Icc 0 T, U t ∈ Solenoidal Ω
  agrees : U =ᵐ[time T] fun t => val Ω (w t)
  equation : ∀ t ∈ Icc 0 T, ∀ z : X Ω,
    ⟪val Ω z,U t⟫_ℝ = ⟪val Ω z,x⟫_ℝ + ∫ r in (0:ℝ)..t, rhs l ν w F r z

def Solves (l : VelocityInterpolation Ω K) (ν : ℝ) (x : H Ω)
    (B : V Ω T →L[ℝ] Load Ω T) (F : Load Ω T) (w : V Ω T) : Prop :=
  ∃ U, Path l ν x w (F + B w) U

theorem Path.dual (a : Path l ν x w F U) : MemLp (rhs l ν w F) 2 (time T) := by
  obtain ⟨E,hE⟩ := isCompact_Icc.exists_bound_of_continuousOn a.continuous
  apply MemLp.add _ (Lp.memLp F)
  apply velocityRHS_memLp l ν (Lp.memLp w) MemLp.zero (E := E)
  filter_upwards [a.agrees,ae_restrict_mem measurableSet_Icc] with t ht ht'
  rw [← ht]
  exact hE t ht'

theorem Path.subtract (a : Path l ν x w F U) (b : Path l ν y v G W) :
    (U-W) =ᵐ[time T] fun t => val Ω (w t - v t) := by
  filter_upwards [a.agrees,b.agrees] with t h₁ h₂
  rw [Pi.sub_apply,h₁,h₂,map_sub]

theorem Path.power (a : Path l ν x w F U) (b : Path l ν y v G W)
    (h : Domain Ω Γ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖(U-W) t‖^2 = ‖x-y‖^2 +
      2 * ∫ r in (0:ℝ)..t, (rhs l ν w F - rhs l ν v G) r (w r - v r) := by
  obtain ⟨m⟩ := dirichlet_modes h.isOpen h.bounded
  have hz (s) (hs : s ∈ Icc 0 T) : (U-W) s ∈ Solenoidal Ω :=
    (Solenoidal Ω).sub_mem (a.tangent s hs) (b.tangent s hs)
  have hx : x-y ∈ Solenoidal Ω := by
    simpa only [Pi.sub_apply,a.initial,b.initial] using hz 0 ⟨le_rfl,ht.1.trans ht.2⟩
  refine h.trajectory_power m (x-y) hx (⇑w - ⇑v) (rhs l ν w F - rhs l ν v G)
    (EnergyVelocity.dual_sub a.dual b.dual)
    ((Lp.memLp w).sub (Lp.memLp v)) _ hz (a.subtract b) ?_ t ht
  intro s hs i
  have hi {D : ℝ → X Ω →L[ℝ] ℝ} (hd : MemLp D 2 (time T)) :
      IntervalIntegrable (fun r => D r (h.modeJet m i)) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (IntegrableOn.mono_set ((h.mode_load_memLp m D hd i).integrable (by norm_num))
        (Icc_subset_Icc_right hs.2))
  rw [Domain.coeff,Pi.sub_apply,inner_sub_right,inner_sub_right,← h.modeJet_val,
    a.equation s hs,b.equation s hs]
  simp only [Pi.sub_apply,sub_apply]
  rw [intervalIntegral.integral_sub (hi a.dual) (hi b.dual)]
  abel

theorem path_zero (l : VelocityInterpolation Ω K) (ν T : ℝ) :
    Path (T := T) l ν 0 0 0 0 := by
  refine ⟨continuousOn_const,rfl,fun _ _ => (Solenoidal Ω).zero_mem,?_,?_⟩
  · filter_upwards [Lp.coeFn_zero (X Ω) 2 (time T)] with t h
    change (0 : H Ω) = val Ω ((0 : V Ω T) t)
    rw [h,Pi.zero_apply,map_zero]
  · intro t ht z
    have hz : (∫ r in (0:ℝ)..t, rhs l ν (0 : V Ω T) 0 r z) = 0 := by
      refine Eq.trans ?_ (intervalIntegral.integral_zero (a := 0) (b := t) (μ := volume) (E := ℝ))
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le ht.1]
      have hsub : Ioc (0:ℝ) t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans
        (Icc_subset_Icc_right ht.2)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (Lp.coeFn_zero (X Ω) 2 (time T)),ae_restrict_of_ae_restrict_of_subset hsub
          (Lp.coeFn_zero (X Ω →L[ℝ] ℝ) 2 (time T))] with r hw hf
      simp only [rhs,Pi.add_apply,add_apply,velocityRHS_apply]
      rw [hw,hf,Pi.zero_apply]
      simp [convectionForm,show ∀ j, l.row j 0 0 = 0 by
        intro j; simpa using l.row_smul_left j 0 0 0]
    rw [hz,add_zero]
    rfl

theorem solves_zero (l : VelocityInterpolation Ω K) (ν : ℝ)
    (B : V Ω T →L[ℝ] Load Ω T) : Solves l ν 0 B 0 0 := by
  refine ⟨0,?_⟩
  rw [B.map_zero,add_zero]
  exact path_zero l ν T

/-- Pull the numerical coercivity constant from the Dirichlet inverse. -/
def δ (h : Domain Ω Γ) (ν : ℝ) :=
  ν / (2 * (‖(reconstruction h.curl_bijective).toContinuousLinearMap‖ + 1)^2)

theorem δ_pos (h : Domain Ω Γ) (hν : 0 < ν) : 0 < δ h ν := by
  unfold δ
  positivity

theorem δ_le (h : Domain Ω Γ) (hν : 0 < ν) (z : X Ω) :
    2 * δ h ν * ‖z‖^2 ≤ ν * ‖curl Ω z‖^2 := by
  let R := (reconstruction h.curl_bijective).toContinuousLinearMap
  have hz : ‖z‖ ≤ (‖R‖ + 1) * ‖curl Ω z‖ := by
    calc
      _ = ‖R (curl Ω z)‖ := congrArg norm (reconstruction_curl h.curl_bijective z).symm
      _ ≤ ‖R‖ * ‖curl Ω z‖ := R.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2)
    (mul_nonneg (by norm_num) (δ_pos h hν).le)).trans_eq ?_
  change 2 * (ν / (2*(‖R‖+1)^2)) * _ = _
  have hp : 0 < ‖R‖ + 1 := by positivity
  field_simp

private theorem young {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    2*x*y ≤ d/2*y^2 + (2/d)*x^2 := by
  field_simp
  nlinarith [sq_nonneg (d*y-2*x)]

theorem difference_power (h : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hν : 0 < ν) (hB : Bounded B M) (w v : V Ω T) (F G : Load Ω T) :
    ∀ᵐ t ∂time T,
      2 * (rhs l ν w (F+B w) - rhs l ν v (G+B v)) t (w t - v t) +
        δ h ν * ‖w t - v t‖^2 ≤
      (2 / δ h ν) * ‖(F-G) t‖^2 +
        (2 / δ h ν * M^2 + 4*K^2/ν * ‖v t‖^2) * ‖val Ω (w t - v t)‖^2 := by
  filter_upwards [Lp.coeFn_sub w v,Lp.coeFn_add F (B w),Lp.coeFn_add G (B v),
    Lp.coeFn_sub F G,Lp.coeFn_sub (B w) (B v),hB (w-v)] with t hw hF hG hd hb hbt
  let z := w t - v t
  have hp := h.difference_power l hν 0 w v t
  have he : ((F-G) t) z ≤ ‖(F-G) t‖ * ‖z‖ :=
    (le_abs_self _).trans (((F-G) t).le_opNorm z)
  have hh : B (w-v) t z ≤ M * ‖w t - v t‖ * ‖val Ω z‖ := by
    simpa only [hw,Pi.sub_apply] using (le_abs_self _).trans (hbt z)
  rw [B.map_sub,hb] at hh
  rw [hd] at he
  simp only [rhs,Pi.sub_apply,Pi.add_apply,hF,hG,hd,add_apply,sub_apply,z] at hp he hh ⊢
  have hδ := δ_pos h hν
  have hy := young hδ ‖F t - G t‖ ‖z‖
  have hy' := young hδ (M*‖val Ω z‖) ‖z‖
  have hz := δ_le h hν z
  unfold z at hy hy' hz
  linear_combination hp + 2 * he + 2 * hh + hy + hy' + hz

end SingleControl.Cone.Rough
