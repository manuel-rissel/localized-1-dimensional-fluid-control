module

public import SingleControl.PulsePassage
public import Boundary.FinalRegularity
import Mathlib.Tactic.Linarith

/-!
# Restart on a free terminal interval

The global velocity can have jumps before the last free interval.
On the interval the integrated equations imply continuity, via the
energy-space modal series, and give an ordinary energy solution from
each restart time.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 1500000

variable {Ω Γ : Set Plane} {K T b s : ℝ} {l : VelocityInterpolation Ω K}

structure FinalBalance (l : VelocityInterpolation Ω K) (b : ℝ)
    (f : Lp (H Ω) 2 (time T)) (u : V Ω T) (U : ℝ → H Ω) : Prop where
  tangent : ∀ t ∈ Icc b T, U t ∈ Solenoidal Ω
  agrees : U =ᵐ[time T] fun t => val Ω (u t)
  energy : ∃ E : ℝ, ∀ᵐ t ∂time T, ‖val Ω (u t)‖ ≤ E
  equation : ∀ s t, b ≤ s → s ≤ t → t ≤ T → ∀ z : X Ω,
    ⟪val Ω z,U t⟫_ℝ = ⟪val Ω z,U s⟫_ℝ + ∫ r in s..t, velocityRHS l 1 f u r z

variable {f : Lp (H Ω) 2 (time T)} {u : V Ω T} {U : ℝ → H Ω}

private theorem continuous_of_modes (dom : Domain Ω Γ) {b : ℝ} (hb : 0 ≤ b)
    {w : ℝ → X Ω} {U : ℝ → H Ω} {D : ℝ → X Ω →L[ℝ] ℝ}
    (hw : MemLp w 2 (time b)) (hd : MemLp D 2 (time b))
    (ht : ∀ t ∈ Icc 0 b, U t ∈ Solenoidal Ω) (ha : U =ᵐ[time b] fun t => val Ω (w t))
    (he : ∀ t ∈ Icc 0 b, ∀ z : X Ω,
      ⟪val Ω z,U t⟫_ℝ = ⟪val Ω z,U 0⟫_ℝ + ∫ r in (0:ℝ)..t, D r z) :
    ContinuousOn U (Icc 0 b) := by
  obtain ⟨m⟩ := dirichlet_modes dom.isOpen dom.bounded
  have hm (i : m.ι) (t : ℝ) (h : t ∈ Icc 0 b) :
      ⟪(m.velocity i).val,U t⟫_ℝ = dom.coeff m (U 0) D i t := by
    rw [Domain.coeff,← dom.modeJet_val]
    exact he t h _
  obtain ⟨W,hc,_,ht',_,he',_⟩ := dom.continuous_velocity m (U 0)
    (ht 0 (left_mem_Icc.mpr hb)) w D hd hw hb (by
      intro i
      filter_upwards [ha,ae_restrict_mem measurableSet_Icc] with t hu h
      rw [← hu,hm i t h])
  refine hc.congr ?_
  intro t h
  have h₁ := dom.velocity_series m (ht t h)
  have h₂ := dom.velocity_series m (ht' t h)
  simp_rw [fun i => hm i t h] at h₁
  simp_rw [he' t h] at h₂
  exact h₁.unique h₂

theorem FinalBalance.restart (q : FinalBalance l b f u U)
    (dom : Domain Ω Γ) (hb : 0 ≤ b) (hs : s ∈ Icc b T) :
    ∃ a : EnergyVelocity Ω 1 (T-s) (U s) (fun r => f (s+r)),
      a.U = (fun r => U (s+r)) ∧ a.w = (fun r => u (s+r)) := by
  have h₀ := hb.trans hs.1
  have hsub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left h₀
  have hm : MapsTo (fun t => s+t) (Icc 0 (T-s)) (Icc s T) := by
    rintro t ⟨h₁,h₂⟩
    exact ⟨le_add_of_nonneg_right h₁,by linarith⟩
  have hμ := EnergyVelocity.restart_measure s T
  have hE := ((Lp.memLp u).mono_measure (Measure.restrict_mono_set _ hsub)).comp_measurePreserving hμ
  have hF := ((Lp.memLp f).mono_measure (Measure.restrict_mono_set _ hsub)).comp_measurePreserving hμ
  have ha := hμ.quasiMeasurePreserving.ae_eq_comp
    (ae_restrict_of_ae_restrict_of_subset hsub q.agrees)
  have ht (t : ℝ) (h : t ∈ Icc 0 (T-s)) : U (s+t) ∈ Solenoidal Ω :=
    q.tangent _ (Icc_subset_Icc_left hs.1 (hm h))
  have he (t : ℝ) (h : t ∈ Icc 0 (T-s)) (z : X Ω) :
      ⟪val Ω z,U (s+t)⟫_ℝ = ⟪val Ω z,U s⟫_ℝ +
        ∫ r in (0:ℝ)..t, velocityRHS l 1 (fun r => f (s+r)) (fun r => u (s+r)) r z := by
    let P := fun y => velocityRHS l 1 f u y z
    change _ = _ + ∫ r in (0:ℝ)..t, P (s+r)
    rw [intervalIntegral.integral_comp_add_left P s,add_zero]
    exact q.equation s (s+t) hs.1 (hm h).1 (hm h).2 z
  obtain ⟨E,hbnd⟩ := q.energy
  have hd := velocityRHS_memLp l 1 hE hF (E := E)
    (hμ.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset hsub hbnd))
  have hc : ContinuousOn (fun r => U (s+r)) (Icc 0 (T-s)) := by
    apply continuous_of_modes dom (sub_nonneg.mpr hs.2) hE hd ht ha
    intro t h z
    simpa only [add_zero,Function.comp_def] using he t h z
  refine ⟨⟨fun r => U (s+r),fun r => u (s+r),hc,by rw [add_zero],ht,hE,ha,?_⟩,rfl,rfl⟩
  intro k l' t h z
  rw [velocityRHS_indep l' l]
  exact he t h z

end SingleControl.Pulse.Cartesian
