module

public import SingleControl.PulseLiftCost
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Lifted equation on a single time slice
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.SlotEnergy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {z W ψ Z q : Scalar Ω} {G D V P H₀ F J : H Ω}
  {A B C R a b e : ℝ} {dom : Domain Ω Γ}

theorem transport_law (h : Wind V) (hl : SmoothLift z D B)
    (hg : DirichletGraph (Z-a • z) (G-a • D))
    (hp : WeakPoisson z ψ H₀) (ha : |a| ≤ A) (he : |e| ≤ A)
    (hw : ‖recover dom (W-Z)‖^2 ≤ C) (hr : factor dom A B ≤ R)
    (ht : Transports Z (air dom W V (a+b)) (P-J)) (F : H Ω) :
    TransportLaw (Z-a • z) (G-a • D) (P-G+turnField Ω F+e • H₀)
      (turnField Ω F - a • D) J (charge dom z V A B C b) R := by
  have hq : Z-a • z+a • z = Z := sub_add_cancel _ _
  have ht' : Transports (Z-a • z+a • z) (air dom W V (a+b)) (P-J) := hq.symm ▸ ht
  have hw' : ‖recover dom (W-(Z-a • z+a • z))‖^2 ≤ C := by rwa [hq]
  exact ⟨_,_,h.remove hl hg ht',lift_bound (b := b) h hl hg hp ha he hw' hr,by abel⟩

private theorem split (u v w : Vec) (r c b : ℝ) :
    (r+c) • (u+v+b • w)-b • (c • w)-c • (v+u) = r • (u+v+b • w) := by
  simp only [add_smul,smul_add,smul_comm b c]
  abel

theorem during (h : Wind V) (hw : W = Z+q)
    (ha : Flux.Advects dom W (a • V) V b P)
    (hq : Flux.Valid dom q Z (a • V)) :
    Transports Z (air dom W V (a+b))
      (P-b • Flux.term q V-Flux.extra dom q Z (a • V)) := by
  have hv : Flux.Product q V := by
    obtain ⟨M,_,hm⟩ := h
    exact (Lp.memLp (M q)).ae_eq (hm q)
  have h₁ : ⇑(Flux.extra dom q Z (a • V)) =ᵐ[volume.restrict Ω] fun x =>
      q x • ((a • V : H Ω) x + recover dom W x) := by
    filter_upwards [hq.wall.ae,hq.nonlinear.ae,Lp.coeFn_add (a • V) (recover dom q),
      Lp.coeFn_add (recover dom Z) (recover dom q),
      Lp.coeFn_add (Flux.term q (a • V+recover dom q)) (Flux.term q (recover dom Z))]
      with x h₁ h₂ h₃ h₄ h₅
    rw [Flux.extra,h₅,Pi.add_apply,h₁,h₂,h₃,Pi.add_apply,hw,map_add,h₄,Pi.add_apply]
    rw [← smul_add,add_right_comm,add_assoc]
  have hsum : ⇑W =ᵐ[volume.restrict Ω] ⇑Z + ⇑q := hw.symm ▸ Lp.coeFn_add Z q
  filter_upwards [ha,hv.ae,h₁,hsum,Lp.coeFn_smul b (Flux.term q V),
    Lp.coeFn_sub P (b • Flux.term q V),Lp.coeFn_sub (P-b • Flux.term q V)
      (Flux.extra dom q Z (a • V)),Lp.coeFn_add (recover dom W) ((a+b) • V),
      Lp.coeFn_smul (a+b) V,Lp.coeFn_smul a V] with x ht hv' hj hw' h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₄,Pi.sub_apply,h₃,Pi.sub_apply,h₂,Pi.smul_apply,ht,hv',hj,hw',Pi.add_apply,
    air,h₅,Pi.add_apply,h₆,Pi.smul_apply,add_smul a b,← add_assoc,h₇,Pi.smul_apply]
  exact split _ _ _ _ _ _

theorem outside (ha : Flux.Advects dom W (a • V) V 0 P) :
    Transports W (air dom W V (a+0)) (P-0) := by
  rw [sub_zero,add_zero]
  filter_upwards [ha,Lp.coeFn_add (recover dom W) (a • V)] with x hx h'
  rw [hx,air,h',Pi.add_apply,zero_smul,add_zero]

end SingleControl.Pulse.Cartesian.SlotEnergy
