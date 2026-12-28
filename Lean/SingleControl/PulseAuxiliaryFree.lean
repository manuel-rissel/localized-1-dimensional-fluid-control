module

public import SingleControl.PulseCoast
import Mathlib.Tactic.Abel

/-!
# The last free interval for the paths on both sides of the limit
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 900000

variable {Ω A Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {h T Δ C K b : ℝ} {dom : Domain (interior A) Γ} {Z : ℝ → Scalar (interior A)}

theorem Auxiliary.Equation.final {l : VelocityInterpolation (interior A) K}
    {x : H (interior A)} {u : V (interior A) T} {F : Load (interior A) T}
    {q : Auxiliary dom T Δ h C p Z} {f : Lp (H (interior A)) 2 (time T)}
    (eq : q.Equation l x u F) (hb : 0 ≤ b) (hf : BodyOnly b F f)
    (hs : ∀ t ∈ Icc 0 T, ‖recover dom (Z t)‖ ≤ C)
    (hend : ∀ i, (p i).stop ≤ b) :
    FinalBalance l b f u (fun t => recover dom (Z t)) := by
  have he : ∃ E : ℝ, ∀ᵐ t ∂time T, ‖val (interior A) (u t)‖ ≤ E := by
    refine ⟨C,?_⟩
    filter_upwards [eq.represents,ae_restrict_mem measurableSet_Icc] with t ht ht'
    rw [ht]
    exact hs _ ht'
  let J (z : X (interior A)) :=
    q.prefixJump b (curl (interior A) z) - q.prefixFlux b (testGradient z)
  apply final_balance (x := x) (u := u) (U := fun t => recover dom (Z t)) hb hf (fun t _ => val_mem (interior A)
    (reconstruction dom.curl_bijective (Z t))) (eq.represents.mono fun _ h => h.symm) he J
  intro t ht z
  have h := eq.integrated z t (Icc_subset_Icc_left hb ht)
  dsimp only at h
  rw [eq.initial,real_inner_comm,real_inner_comm _ x,
    ← intervalIntegral.integral_of_le (hb.trans ht.1)] at h
  rw [h]
  unfold J prefixJump prefixFlux
  rw [Finset.sum_add_distrib,Finset.sum_neg_distrib]
  have hm (i : ι) : Ioc 0 t ∩ Flux.times (p i).stop (p i).r =
      Ioc 0 b ∩ Flux.times (p i).stop (p i).r := Set.ext (fun _ =>
    ⟨fun h => ⟨⟨h.1.1,h.2.2.trans (hend i)⟩,h.2⟩,
     fun h => ⟨⟨h.1.1,h.1.2.trans ht.1⟩,h.2⟩⟩)
  simp only [hm,hend,fun i => (hend i).trans ht.1,ite_true]
  abel

variable {m : ℕ} {d : ListData m} {x y : ℝ} {D : Fin m → Scalar Ω →L[ℝ] ℝ}

theorem Effective.body {G F : Load Ω T} {f : Lp (H Ω) 2 (time T)}
    (hg : Effective d D x y G) (hb : 0 ≤ b) (hy : y < b) (hf : BodyOnly b F f) :
    BodyOnly b (F+G) f := by
  have hsub : Icc b T ⊆ Icc 0 T := Icc_subset_Icc_left hb
  filter_upwards [hf,ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset hsub hg,
    ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_add F G)] with t h₁ ht h₂ h₃
  rw [h₃,Pi.add_apply,h₁]
  have he : t ∉ Ioc x y := fun h => (hy.trans_le ht.1).not_ge h.2
  have hz : G t = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    rw [h₂ z,wallLoad,indicator_of_notMem he,zero_apply,zero_apply]
  rw [hz,add_zero]

end SingleControl.Pulse.Cartesian
