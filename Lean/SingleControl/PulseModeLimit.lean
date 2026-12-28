module

public import SingleControl.ConeEnergy
public import Boundary.ModeRHS
public import Boundary.StressLimit
public import Boundary.AllTests
public import Boundary.ContinuousVelocity
import Mathlib.Tactic.Abel

/-!
# Passage in the background terms of the velocity equation

Weak graph convergence suffices for the viscous term and every fixed
continuous linear load, including the prescribed drift acting on curl.
Strong velocity convergence controls the quadratic stress.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 1500000

variable {Ω Γ : Set Plane} {K ν T E M : ℝ} {t : ℝ}

theorem eval_memLp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : E) {F : ℝ → E →L[ℝ] ℝ} (hf : MemLp F 2 (time T)) :
    MemLp (fun t => F t z) 2 (time T) := by
  let B : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ z
  exact B.comp_memLp' hf

theorem load_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ht : t ∈ Icc 0 T) (z : E) :
    ∃ L : Lp (E →L[ℝ] ℝ) 2 (time T) →L[ℝ] ℝ, ∀ F, L F = ∫ r in (0:ℝ)..t, F r z := by
  obtain ⟨A,ha⟩ := interval_functional ht
  let B : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ z
  refine ⟨A.comp (B.compLpL 2 (time T)),fun F => ?_⟩
  change A _ = _
  rw [ha]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  exact ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) (B.coeFn_compLpL F)

theorem mode_split (dom : Domain Ω Γ) (m : DirichletModes Ω)
    (l : VelocityInterpolation Ω K) (ν : ℝ) (F : Load Ω T) (w : V Ω T)
    (he : ∀ᵐ r ∂time T, ‖val Ω (w r)‖ ≤ E) (i : m.ι) (ht : t ∈ Icc 0 T) :
    (∫ r in (0:ℝ)..t, rhs l ν w F r (dom.modeJet m i)) =
    (∫ r in (0:ℝ)..t, dom.modalRHS m l ν 0 i w he r) +
    (∫ r in (0:ℝ)..t, F r (dom.modeJet m i)) := by
  have hi {f : ℝ → ℝ} (hf : MemLp f 2 (time T)) : IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (IntegrableOn.mono_set (hf.integrable (by norm_num)) (Icc_subset_Icc_right ht.2))
  have hF : MemLp (fun r => F r (dom.modeJet m i)) 2 (time T) :=
    eval_memLp (dom.modeJet m i) (Lp.memLp F)
  rw [← intervalIntegral.integral_add (hi (Lp.memLp _)) (hi hF)]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  apply ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  filter_upwards [dom.modalRHS_ae m l ν 0 i w he,Lp.coeFn_zero (H Ω) 2 (time T)]
    with r hm hz
  simp only [rhs,Pi.add_apply,add_apply,velocityRHS_apply,hm,hz,Pi.zero_apply,inner_zero_right]
  abel

theorem mode_passage (dom : Domain Ω Γ) (m : DirichletModes Ω)
    (l : VelocityInterpolation Ω K) (ν : ℝ)
    (u : ℕ → V Ω T) (w : V Ω T) (F : ℕ → Load Ω T) (D : Load Ω T)
    (he : ∀ n, ∀ᵐ r ∂time T, ‖val Ω (u n r)‖ ≤ E)
    (hw : ∀ᵐ r ∂time T, ‖val Ω (w r)‖ ≤ E)
    (hb : ∀ n, ‖(curl Ω).compLpL 2 (time T) (u n)‖ ≤ M)
    (hv : Tendsto (fun n => (val Ω).compLpL 2 (time T) (u n)) atTop
      (𝓝 ((val Ω).compLpL 2 (time T) w)))
    (hg : ∀ L : V Ω T →L[ℝ] ℝ, Tendsto (fun n => L (u n)) atTop (𝓝 (L w)))
    (hd : ∀ L : Load Ω T →L[ℝ] ℝ, Tendsto (fun n => L (F n)) atTop (𝓝 (L D)))
    (i : m.ι) (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => ∫ r in (0:ℝ)..t, rhs l ν (u n) (F n) r (dom.modeJet m i))
      (Ultrafilter.of (atTop : Filter ℕ))
      (𝓝 (∫ r in (0:ℝ)..t, rhs l ν w D r (dom.modeJet m i))) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hs := fun j => l.stress_limit j u w he hw hb hv
  have h := dom.mode_rhs_limit m l ν 0 u w he hw U hU
    (fun L => (hg L).mono_left hU) hs i t ht
  obtain ⟨L,hL⟩ := load_integral ht (dom.modeJet m i)
  have hf := (hd L).mono_left hU
  simp only [hL] at hf
  have hm (n) := mode_split dom m l ν (F n) (u n) (he n) i ht
  simp only [hm,mode_split dom m l ν D w hw i ht]
  exact h.add hf

end SingleControl.Pulse.Cartesian
