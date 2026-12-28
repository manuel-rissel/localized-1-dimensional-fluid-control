module
public import SingleControl.JointWallMomentum

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Viscosity scaling in both wall Green formulas -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


open scoped InnerProductSpace
variable {ν : ℝ} {A : K → ℝ → ℝ}


theorem scaled_boundary (ν w : ℝ) (f g : ℝ → ℝ) (J : Set ℝ) :
    (∫ y in J, f y * (ν * w * g y)) = ν * ∫ y in J, f y * (w * g y) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by ring

theorem scaled_normal (ν : ℝ) (V : H Ω) (ψ : Plane → ℝ) :
    (∫ x in Ω, ⟪gradient ψ x, (ν • V : H Ω) x⟫_ℝ) =
      ν * ∫ x in Ω, ⟪gradient ψ x,V x⟫_ℝ := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul ν V] with x hx
  rw [hx,Pi.smul_apply,real_inner_smul_right]

theorem scaled_vorticity (ν : ℝ) (q z : Scalar Ω) (ψ : Plane → ℝ) (i : Fin 2) :
    (∫ x in Ω, (ν • q : Scalar Ω) x * fderiv ℝ ψ x (axis i) +
      (ν • z : Scalar Ω) x * ψ x) =
      ν * ∫ x in Ω, q x * fderiv ℝ ψ x (axis i) + z x * ψ x := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul ν q,Lp.coeFn_smul ν z] with x hx hx'
  rw [hx,hx',Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

def physical_motion (hν : 0 < ν) (hT : 0 < T)
    (s : Motion m φ 1 (ν*T) (reduced ν F) α) :
    Motion m φ ν T F (amplitude ν α) where
  U t := ν • s.U (ν*t)
  u t := ν • s.u (ν*t)
  vort t := ν • s.vort (ν*t)
  Dvort i t := ν • s.Dvort i (ν*t)
  continuous := by
    have hc : Continuous (fun t : ℝ => ν*t) := continuous_const.mul continuous_id
    have hi : MapsTo (fun t => ν*t) (Icc 0 T) (Icc 0 (ν*T)) :=
      fun _ ht => ⟨mul_nonneg hν.le ht.1,mul_le_mul_of_nonneg_left ht.2 hν.le⟩
    exact (s.continuous.comp hc.continuousOn hi).const_smul ν
  energy := (time_L2 hν s.energy).const_smul ν
  value := by
    intro t ht
    change (ν • (s.u (ν*t)).val : Jet Ω) 0 = _
    rw [PiLp.smul_apply,s.value _ ⟨mul_pos hν ht.1,mul_le_mul_of_nonneg_left ht.2 hν.le⟩]
  curl := fun _ ht => scaled_curl ν
    (s.curl _ ⟨mul_pos hν ht.1,mul_le_mul_of_nonneg_left ht.2 hν.le⟩)
  curl_continuous := by
    have hc : Continuous (fun t : ℝ => ν*t) := continuous_const.mul continuous_id
    have hi : MapsTo (fun t => ν*t) (Ioc 0 T) (Ioc 0 (ν*T)) :=
      fun _ ht => ⟨mul_pos hν ht.1,mul_le_mul_of_nonneg_left ht.2 hν.le⟩
    exact (s.curl_continuous.comp hc.continuousOn hi).const_smul ν
  curl_energy := fun _ ha i =>
    (time_memLp hν (s.curl_energy _ (mul_pos hν ha) i)).const_smul ν
  momentum := physical_momentum hν hT s.momentum
  normal := by
    intro t ht ψ hψ hk
    have hi : ν*t ∈ Icc 0 (ν*T) := ⟨mul_nonneg hν.le ht.1,mul_le_mul_of_nonneg_left ht.2 hν.le⟩
    rw [scaled_normal,s.normal _ hi ψ hψ hk]
    exact (scaled_boundary ν (α (ν*t)) (fun y => ψ (c.ξ y)) (fun y => m.v y - m.u y) _).symm
  vorticity := by
    filter_upwards [(time_ae_zero hν).ae s.vorticity] with t ht
    intro i ψ hψ hk
    rw [scaled_vorticity,ht i ψ hψ hk]
    exact (scaled_boundary ν (α (ν*t)) (fun y => ψ (c.ξ y) * c.n y i) φ _).symm

theorem physical_ends {x : H Ω} {y : X Ω} (hν : 0 < ν) (hT : 0 < T)
    (h : Ends m φ 1 (ν*T) (ν⁻¹ • x) (reduced ν F) α y) :
    Ends m φ ν T x F (amplitude ν α) (ν • y) := by
  obtain ⟨s,hx,hy⟩ := h
  refine ⟨physical_motion hν hT s,?_,?_⟩
  · change ν • s.U (ν * 0) = _
    rw [mul_zero,hx,smul_inv_smul₀ hν.ne']
  change ν • s.U (ν*T) = _
  rw [hy,map_smul]

end SingleControl.JointWall
