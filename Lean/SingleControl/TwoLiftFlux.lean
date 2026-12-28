module
public import SingleControl.TwoLiftMultipliers
public import SingleControl.PulseSlotMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Flux primitives and products for the time-dependent lift -/
@[expose] public noncomputable section
namespace SingleControl.TwoLift
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.Pulse.Cartesian
open Planar.WallData (read read_ae)
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {h : Domain Ω Γ}
  {T : ℝ} {Y : H Ω} {x : Scalar Ω} {F G P J D : ℝ → H Ω}
  {α a b : ℝ → ℝ} {W Z : ℝ → Scalar Ω} {z₀ z₁ : Scalar Ω} {D₀ D₁ : H Ω}
  {ζ₀ ζ₁ : Plane → ℝ} {g : Signals c T}
local notation "μ" => volume.restrict Ω


theorem sum_flux (h : Domain Ω Γ) (T : ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (z₀ z₁ : Scalar Ω) : ∃ J : ℝ → H Ω, Continuous J ∧
      WeakFlux T (fun t => a t • z₀ + b t • z₁) J := by
  obtain ⟨L,_,hl⟩ := weak_poisson_compact h.isOpen h.bounded
  obtain ⟨_,hp⟩ := hl z₀
  obtain ⟨_,hq⟩ := hl z₁
  have h₁ := ((ha.continuous_deriv (by simp)).smul (continuous_const (y := L z₀))).neg
  have h₂ := ((hb.continuous_deriv (by simp)).smul (continuous_const (y := L z₁))).neg
  exact ⟨_,h₁.add h₂,Injection.flux_add (SlotEnergy.lift_flux hp ha T)
    (SlotEnergy.lift_flux hq hb T) (Injection.compact_mem h₁.continuousOn)
    (Injection.compact_mem h₂.continuousOn)⟩

theorem time_multipliers (h : Domain Ω Γ) (hY : ProfileLift p Y)
    (hα : Continuous α) (ha : Continuous a) (hb : Continuous b)
    (h₀ : ContDiff ℝ ∞ ζ₀) (h₁ : ContDiff ℝ ∞ ζ₁) :
    let Z := fun t => a t • read h h₀.continuous + b t • read h h₁.continuous
    ∃ M N : ℝ → Operator Ω, Continuous M ∧ Continuous N ∧
      (∀ t, Right (M t) (recover h (Z t) + α t • Y)) ∧ (∀ t, Left h (N t) (Z t)) := by
  obtain ⟨U,V,hu,hv⟩ := multipliers h h₀
  obtain ⟨U',V',hu',hv'⟩ := multipliers h h₁
  obtain ⟨_,_,hy⟩ := JointWall.harmonic_bound h hY
  obtain ⟨A,hA⟩ := bounded_multiplier ⟨_,hy⟩
  have hA' : Right A Y := hA
  refine ⟨fun t => a t • U + b t • U' + α t • A,fun t => a t • V + b t • V',?_,?_,?_,?_⟩
  · exact ((ha.smul continuous_const).add (hb.smul continuous_const)).add
      (hα.smul continuous_const)
  · exact (ha.smul continuous_const).add (hb.smul continuous_const)
  · intro t
    simp only [map_add,map_smul]
    exact ((hu.smul _).add (hu'.smul _)).add (hA'.smul _)
  · intro t
    exact (hv.smul _).add (hv'.smul _)

theorem mixed_product {M N : Operator Ω} {V Q : H Ω}
    (hm : Right M (recover h z₁ + V)) (hn : Left h N z₁)
    (hq : ∀ᵐ y ∂μ, Q y = z₀ y • recover h z₀ y) :
    ∀ᵐ y ∂μ, (Q + M z₁ + (M + N) z₀ : H Ω) y =
      (z₀+z₁ : Scalar Ω) y • (recover h (z₀+z₁) y + V y) := by
  rw [add_apply,map_add]
  filter_upwards [hq,hm z₁,hm z₀,hn z₀,Lp.coeFn_add (Q + M z₁) (M z₀ + N z₀),
    Lp.coeFn_add Q (M z₁),Lp.coeFn_add (M z₀) (N z₀),Lp.coeFn_add z₀ z₁,
    Lp.coeFn_add (recover h z₁) V,Lp.coeFn_add (recover h z₀) (recover h z₁)]
    with y h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  simp only [h₄,h₅,h₆,h₇,h₉,Pi.add_apply,h₀,h₁,h₂,h₃,h₈,add_smul,smul_add]
  abel

end SingleControl.TwoLift
