module
public import SingleControl.CalibrationRate
public import SingleControl.PulseFixedEstimate
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Removing the passive slot from the physical velocity equation -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1800000

variable {Γ Ω : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T M K h γ β C Δ : ℝ}

variable {dom : Domain Ω Γ} {Q : ι → ℝ → Scalar Ω}
  {L R : ι → ℝ → H Ω} {U : ℝ → H Ω} {d : ι → H Ω}
  {D : ℝ → X Ω →L[ℝ] ℝ} {t : ℝ} {u : ℝ → X Ω}
  {old moved incoming : ι → Scalar Ω}

variable {Y : ℝ → H Ω} {V : H Ω} {Z W : ℝ → Scalar Ω} {σ : ι → ℝ → ℝ}
open SingleControl.Pulse.Cartesian.Flux

variable {F G : Load Ω T} {M N : ℝ → Scalar Ω →L[ℝ] H Ω}
  {v : ℝ → X Ω} {l : VelocityInterpolation Ω K}

private theorem pair_change {P J P' J' X Y : H Ω} {b : ℝ} (hp : P = P') (hj : J = J')
    (h : b = ⟪P'+J'-X,Y⟫_ℝ) : b = ⟪P+J-X,Y⟫_ℝ := by rw [hp,hj,h]

theorem signed_rate {A : ℝ → H Ω} {v : Cone.Rough.V Ω T} {B : Cone.Rough.V Ω T →L[ℝ] Load Ω T}
    (hp : Packed T Δ p) (hV : ∀ᵐ x ∂volume.restrict Ω, ‖V x‖ ≤ C) (hc : 0 ≤ C)
    (hM : Multiplies T A M) (hN : Multiplies T Y N) (hB : Transported B N)
    (ha : ∀ᵐ t ∂time T, A t = Y t + pulseField p σ t • V)
    (hu : ∀ᵐ t ∂time T, curl Ω (u t) = W t)
    (hv : ∀ᵐ t ∂time T, curl Ω (v t) = remainder p Q W t)
    (htrace : ∀ᵐ t ∂time T, TracePair (active p Q t) (pulseField p L t) (fun z => F t z-G t z))
    (hr : ∀ i, ∀ᵐ t ∂volume.restrict (times (p i).stop (p i).r),
      Valid dom (Q i t) (remainder p Q W t) (Y t))
    (l : VelocityInterpolation Ω K) (z : X Ω) :
    ∀ᵐ t ∂time T, Mesh.rate l F M u t z +
      ⟪pulseField p (fun i => signedDrift (σ i) V (Q i) - L i) t,testGradient z⟫_ℝ =
      rhs l 1 v (G+B v) t z -
      ⟪pulseField p (fun i => signedTotal dom (σ i) V (Q i) (remainder p Q W) Y) t,
        testGradient z⟫_ℝ := by
  have hh : ∀ᵐ t ∂time T, ∀ i, t ∈ times (p i).stop (p i).r →
      Valid dom (Q i t) (remainder p Q W t) (Y t) :=
    ae_all_iff.mpr fun i => ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Icc).mp (hr i))
  let S := fun i => signedTotal dom (σ i) V (Q i) (remainder p Q W) Y
  let J := fun i => signedDrift (σ i) V (Q i)
  filter_upwards [Mesh.rate_ae l G hB v,htrace,hM,hN,hu,hv,open_windows p T,hh,ha]
    with t hb hw hm hn hx hy hs hj hA
  rw [pulseField_sub,hb]
  have he : curl Ω (u t) = curl Ω (v t) + active p Q t := by
    rw [hx,hy,remainder,sub_add_cancel]
  refine rate_difference (M := M) (N := N) (P := pulseField p S t) (A := pulseField p J t) z hw he ?_
  have hm' := hm (curl Ω (u t))
  have hn' := hn (curl Ω (v t))
  rw [hA] at hm'
  by_cases ht : ∃ i, t ∈ (p i).window
  · obtain ⟨i,hi⟩ := ht
    rw [field_inside hp hi hs] at hm'
    rw [active_during hp hi] at he
    refine pair_change (field_inside hp hi hs S) (field_inside hp hi hs J) ?_
    refine difference_during dom l (u t) (v t) z (S i t) (Y t) V _ _ (Q i t) (σ i t) ?_ hn' hV hc ?_ he ?_
    · filter_upwards [hm',Lp.coeFn_add (Y t) (σ i t • V),Lp.coeFn_smul (σ i t) V]
        with x hm h₁ h₂
      rw [hm,h₁,Pi.add_apply,h₂,Pi.smul_apply]
    · rw [hy]
      exact hj i ((hs i).mpr hi)
    · rw [hy]
      rfl
  · push Not at ht
    rw [field_outside ht hs,zero_smul,add_zero] at hm'
    rw [active_off ht,add_zero] at he
    have hu' : u t = v t := dom.curl_bijective.1 he
    rw [hu'] at hm'
    have hl : M t (curl Ω (v t)) = N t (curl Ω (v t)) := Lp.ext (by filter_upwards [hm',hn'] with x h₁ h₂ using h₁.trans h₂.symm)
    refine pair_change (field_outside ht hs S) (field_outside ht hs J) ?_
    rw [hu',hl]
    simp

end SingleControl.Calibration
