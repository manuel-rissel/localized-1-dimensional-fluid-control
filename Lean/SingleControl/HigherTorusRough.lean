module
public import SingleControl.HigherEulerWall
public import Planar.Linearised.Torus.Estimates

/-! Physical periodic scalar equation with integrable time sources.
All Sobolev assumptions on the forcing are up to a time null set. -/

@[expose] public noncomputable section
namespace SingleControl.HigherTorus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations.Registry
open Planar.Linearised Planar.Linearised.Periodic
open RealSmoothSobolev (Space)
open SingleControl.HigherEuler
open scoped Topology Interval ContDiff InnerProductSpace
variable {S : ℝ} {Y : ℝ → C(Torus,Plane)} (A : Operators S Y)
local notation "I" => Time S
variable {m : ℕ} {g : ℝ → Scalar} {x : Scalar} {w : I → Scalar} {s t : I}

def IntegrableHs (S : ℝ) (m : ℕ) (g : ℝ → Scalar) : Prop :=
  ∃ b : ℝ → Space m, IntegrableOn b (Icc 0 S) ∧
    ∀ᵐ r ∂volume.restrict (Icc 0 S), physical m (b r) = encode (g r)

variable {b : ℝ → Space m}
theorem source_ae (he : ∀ᵐ r ∂volume.restrict (Icc 0 S), physical m (b r) = encode (g r)) :
    (fun r => scalar m (b r)) =ᵐ[volume.restrict (Icc 0 S)] g :=
  he.mono fun _ h => scalar_encode m h

theorem source_integrable (hg : IntegrableHs S m g) : IntegrableOn g (Icc 0 S) := by
  obtain ⟨b,hb,he⟩ := hg
  exact ((scalar m).integrable_comp hb).congr (source_ae he)

theorem norm_integrable (hg : IntegrableHs S m g) :
    IntegrableOn (fun r => hsNorm m (encode (g r))) (Icc 0 S) := by
  obtain ⟨b,hb,he⟩ := hg
  refine (hb.norm.const_mul period).congr (he.mono fun r hr => ?_)
  exact (physical_norm m (b r)).symm.trans (congrArg (hsNorm m) hr)

def solution (hx : Regular m x) (hb : IntegrableOn b (Icc 0 S)) : C(I × I,Space m) :=
  run (A.transport_laws m) (correction A.path m) hx.up hb

theorem solution_mild (hx : Regular m x) (hb : IntegrableOn b (Icc 0 S))
    (he : ∀ᵐ r ∂volume.restrict (Icc 0 S), physical m (b r) = encode (g r)) (s : I) :
    Mild A.flow.transport (perturbation A.path) x g s
      (fun t => scalar m (solution A hx hb (s,t))) := by
  have hu := (mild (A.transport_laws m) (correction A.path m) hx.up hb s).map hb
    (scalar m) (A.transport_scalar m) (correction_scalar A.path m)
  rw [hx.scalar_up] at hu
  refine ⟨hu.1,fun t => (hu.2 t).trans ?_⟩
  congr 2
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (uIoc_subset_uIcc.trans (uIcc_subset_Icc s.property t.property)) (source_ae he)] with r hr
  exact congrArg (A.flow.transport.op t (A.flow.transport.clip r)) hr

theorem estimate_Hs (hx : Regular m x) (hb : IntegrableOn b (Icc 0 S))
    (he : ∀ᵐ r ∂volume.restrict (Icc 0 S), physical m (b r) = encode (g r)) (s t : I)
    (hst : s ≤ t) :
    hsNorm m (encode (scalar m (solution A hx hb (s,t)))) ≤ A.bound m *
      (hsNorm m (encode x) + ∫ r in (s:ℝ)..(t:ℝ), hsNorm m (encode (g r))) := by
  have h : (s:ℝ) ≤ t := hst
  have hi : (∫ r in (s:ℝ)..(t:ℝ), hsNorm m (encode (g r))) =
      ∫ r in (s:ℝ)..(t:ℝ), period * ‖b r‖ := by
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc s.property t.property)) he] with r hr
    rw [← hr,physical_norm]
  rw [hi,intervalIntegral.integral_const_mul,← hx.norm_up,← mul_add,mul_left_comm _ period,
    intervalIntegral.integral_of_le h,← uIoc_of_le h]
  exact (scalar_norm_le m _).trans (mul_le_mul_of_nonneg_left
    (estimate (A.transport_laws m) (correction A.path m) hx.up hb s t) period_pos.le)

end SingleControl.HigherTorus
