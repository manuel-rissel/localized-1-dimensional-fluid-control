module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ActuatorChart
public import ControlFoundations.PhysicalMatching
public import ControlFoundations.Localized

/-!
# Identification of the physical control profiles

The coordinate square is contained in the control region. Within the
square the profiles are exactly A and F, and they vanish off its image.
Its half-width 3a contains the closed Euclidean disk of radius 3a.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ActuatorFormula
open Set FlowAnalysis Registry PhysicalObservations

def IsPair (ω : Set Torus) (g : Fin 2 → C(Torus,Plane)) : Prop :=
  ∃ z : Plane, ∃ a : ℝ, 0 < a ∧ 10*a < period ∧
    (∀ x : Plane, ‖x‖ ≤ 3*a → toTorus (z+x) ∈ ω) ∧
    (∀ x : Plane, ‖x‖ ≤ 3*a → ∀ i, lift (g i) (z+x) = formula a i x) ∧
    (∀ q, (∀ x : Plane, ‖x‖ ≤ 3*a → toTorus (z+x) ≠ q) → ∀ i, g i q = 0)

theorem physical_pair {ω : Set Torus} (z : Plane) {a : ℝ} (ha : 0 < a)
    (hs : 10*a < 1) (hl : ControlRegionGeometry.localizationSet z a ⊆
      (PeriodGeometry.torusScale period_pos) ⁻¹' ω) :
    IsPair ω (fun i => representativeField (Localized.pair z ha i)) := by
  have hp := period_pos
  have res (x : Plane) (hx : ‖x‖ ≤ 3*(period*a)) :
      ‖period⁻¹ • x‖ ≤ 3*a := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]
    linarith
  have ev (y : Plane) (i : Fin 2) :
      lift (representativeField (Localized.pair z ha i)) (period • y) =
      period • (ControlFoundations.Profiles.profile ha i : Plane → Plane) (y-z) := by
    rw [lift_representativeField,PeriodGeometry.rescale_apply,inv_smul_smul₀ hp.ne']
    rfl
  refine ⟨period • z,period*a,mul_pos hp ha,?_,?_,?_,?_⟩
  · nlinarith
  · intro x hx
    have h : LocalTorusForcing.toTorus (z+period⁻¹ • x) ∈
        ControlRegionGeometry.localizationSet z a := by
      refine ⟨_,?_,rfl⟩
      rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left]
      linarith [res x hx]
    have ht := hl h
    rw [mem_preimage,PeriodGeometry.torusScale_toTorus,smul_add,
      smul_inv_smul₀ hp.ne'] at ht
    exact ht
  · intro x hx i
    have he := ev (z+period⁻¹ • x) i
    rw [smul_add,smul_inv_smul₀ hp.ne',add_sub_cancel_left,chart ha
      (by linarith) _ (res x hx) i,smul_inv_smul₀ hp.ne'] at he
    exact he
  · intro q hout i
    obtain ⟨y,rfl⟩ := PeriodGeometry.toTorus_surjective period q
    have he := ev (period⁻¹ • y) i
    rw [smul_inv_smul₀ hp.ne'] at he
    have hn : LocalTorusForcing.toTorus (period⁻¹ • y-z) ∉ ControlFoundations.Profiles.region a := by
      rintro ⟨x,hx,hx'⟩
      rw [Metric.mem_closedBall,dist_zero_right] at hx
      apply hout (period • x)
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
        nlinarith
      · have ht : LocalTorusForcing.toTorus (z+x) = LocalTorusForcing.toTorus (period⁻¹ • y) := by
          suffices LocalTorusForcing.toTorus (z+x) - LocalTorusForcing.toTorus z =
              LocalTorusForcing.toTorus (period⁻¹ • y) - LocalTorusForcing.toTorus z from
            sub_left_inj.mp this
          rw [← TorusConvolution.toTorus_sub,add_sub_cancel_left,hx',TorusConvolution.toTorus_sub]
        have hp' := congrArg (PeriodGeometry.torusScale hp) ht
        rw [PeriodGeometry.torusScale_toTorus,PeriodGeometry.torusScale_toTorus,
          smul_add,smul_inv_smul₀ hp.ne'] at hp'
        exact hp'
    rw [ControlFoundations.Profiles.profile_zero_outside ha i _ hn,smul_zero] at he
    exact he

end ControlFoundations.ActuatorFormula
