module
public import SingleControl.Theorems.IntegratedCurlVelocity
import Mathlib.Tactic.Positivity

/-! # Uniform smoothing from energy data on a prescribed free interval -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.IntegratedCurl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν μ κ K T s a b t E R C H₀ d : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
  {u : EnergyVelocity Ω ν T x F} {v : EnergyVelocity Ω μ T y G}

theorem elapsed_force (hf : MemLp F 2 (volume.restrict (Icc a T))) :
    MemLp (fun t => F (a+t)) 2 (volume.restrict (Icc 0 (T-a))) :=
  hf.comp_measurePreserving (EnergyVelocity.restart_measure a T)

/-- Every solenoidal initial datum and admissible total force give an
energy solution on the specified interval. No earlier motion is required. -/
theorem evolves (dom : Domain Ω Γ) (hν : 0 < ν) (ha : a < T)
    (hx : x ∈ Solenoidal Ω) (hf : MemLp F 2 (volume.restrict (Icc a T))) :
    Nonempty (EnergyVelocity Ω ν (T-a) x (fun t => F (a+t))) :=
  dom.exists_energy_velocity (sub_pos.mpr ha) hν x hx _ (elapsed_force hf)

private theorem shift_estimate
    {U V D A : ℝ → H Ω} (hb : b ≤ T) (a : ℝ)
    (h : (⨆ t : Icc (b-a) (T-a), ‖strongValue Ω (U t)-strongValue Ω (V t)‖^2) +
      (∫ t in Icc (b-a) (T-a), ‖D t-A t‖^2) ≤ C) :
    (⨆ t : Icc b T, ‖strongValue Ω (U (t.val-a))-strongValue Ω (V (t.val-a))‖^2) +
      (∫ t in Icc b T, ‖D (t-a)-A (t-a)‖^2) ≤ C := by
  rw [sup_shift (fun t => ‖strongValue Ω (U t)-strongValue Ω (V t)‖^2) a b T,
    integral_shift (fun t => ‖D t-A t‖^2) a hb]
  exact h

/-- The complete delay estimate for arbitrary starting time and energy data.
The uniform constant is chosen before both trajectories, the times and
both viscosities. The interval [a,T] is expressed in elapsed time in the
equation and in physical time in the estimate. -/
theorem well_delay (dom : Domain Ω Γ) (hκ : 0 < κ) (H₀ : ℝ)
    (hd : 0 < d) (hE : 0 ≤ E) (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ {T ν μ a b : ℝ}, 0 ≤ a → d ≤ b-a → b ≤ T → T ≤ H₀ → κ ≤ ν → κ ≤ μ →
      ∀ {y : H Ω} {G : ℝ → H Ω} (v : EnergyVelocity Ω μ (T-a) y (fun t => G (a+t))),
      MemLp G 2 (volume.restrict (Icc a T)) → ‖y‖^2 ≤ E → (∫ r in Icc a T, ‖G r‖^2) ≤ R →
      ∀ {x : H Ω} {F : ℝ → H Ω} (u : EnergyVelocity Ω ν (T-a) x (fun t => F (a+t))),
      MemLp F 2 (volume.restrict (Icc a T)) →
      (∃ D, Regular b T (fun t => u.U (t-a)) D) ∧
      (∃ A, Regular b T (fun t => v.U (t-a)) A) ∧
      ∀ D A, Regular b T (fun t => u.U (t-a)) D → Regular b T (fun t => v.U (t-a)) A →
        (⨆ t : Icc b T, ‖strongValue Ω (u.U (t.val-a))-strongValue Ω (v.U (t.val-a))‖^2) +
          (∫ t in Icc b T, ‖D t-A t‖^2) ≤
          C * (‖x-y‖^2 + (∫ r in Icc a T, ‖F r-G r‖^2) + |ν-μ|^2) := by
  obtain ⟨C,hC,h⟩ := delayed dom hκ H₀ hd hE hR
  refine ⟨C,hC,?_⟩
  intro T ν μ a b ha hab hb hH hν hμ y G v hg hy hr x F u hf
  have ht : b-a ∈ Ioc 0 (T-a) := ⟨hd.trans_le hab,sub_le_sub_right hb a⟩
  have hat := sub_nonneg.mp (ht.1.le.trans ht.2)
  have hG : cost (fun r => G (a+r)) 0 (T-a) ≤ R := by
    rw [shifted_cost G hat,cost,← integral_Icc_eq_integral_Ioo]
    exact hr
  obtain ⟨p⟩ := u.positive dom (dom.strong_evolution (hκ.trans_le hν)) (elapsed_force hf) ht
  obtain ⟨q⟩ := v.positive dom (dom.strong_evolution (hκ.trans_le hμ)) (elapsed_force hg) ht
  have hp := (regular dom p).shift
  have hq := (regular dom q).shift
  refine ⟨⟨_,hp⟩,⟨_,hq⟩,?_⟩
  intro D A hD hA
  have hi : (∫ t in Icc b T, ‖D t-A t‖^2) = ∫ t in Icc b T, ‖p.G (t-a)-q.G (t-a)‖^2 := by
    apply integral_congr_ae
    filter_upwards [hD.unique_gradient hp,hA.unique_gradient hq] with t hu hv
    rw [hu,hv]
  have he := h (a := 0) (b := b-a) le_rfl (by rwa [sub_zero]) ht.2
    ((sub_le_self _ ha).trans hH) hν hμ v (elapsed_force hg) (by rw [v.initial]; exact hy)
    hG u (elapsed_force hf) p q
  have he' : cost ((fun r => F (a+r))-(fun r => G (a+r))) 0 (T-a) =
      ∫ r in Icc a T, ‖F r-G r‖^2 := by
    change cost (fun r => (F-G) (a+r)) 0 (T-a) = _
    rw [shifted_cost _ hat,cost,← integral_Icc_eq_integral_Ioo]
    rfl
  rw [he',u.initial,v.initial] at he
  rw [hi,sq_abs]
  exact shift_estimate (U := u.U) (V := v.U) (D := p.G) (A := q.G) hb a he

end SingleControl.Theorems.IntegratedCurl
