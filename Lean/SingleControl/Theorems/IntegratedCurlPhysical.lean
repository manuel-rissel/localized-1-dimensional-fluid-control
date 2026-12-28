module
public import SingleControl.Theorems.IntegratedCurlAverage
public import SingleControl.Theorems.IntegratedCurlTransfer
import Mathlib.Tactic.Positivity

/-! # Energy stability and a simultaneous restart in physical time -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.IntegratedCurl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν μ κ K T s a b t E R C H₀ d : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
  {u : EnergyVelocity Ω ν T x F} {v : EnergyVelocity Ω μ T y G}

theorem penalty_shift (x y : H Ω) (F G : ℝ → H Ω) (ha : a ≤ T) :
    penalty x y (fun t => F (a+t)) (fun t => G (a+t)) (T-a) =
      ‖x-y‖^2 + cost (F-G) a T := by
  exact congrArg (‖x-y‖^2 + ·) (shifted_cost (F-G) ha)

theorem physical_selection (dom : Domain Ω Γ) (hκ : 0 < κ) (H₀ : ℝ)
    (hd : 0 < d) (hE : 0 ≤ E) (hR : 0 ≤ R) :
    ∃ B ≥ 0, ∃ C ≥ 0, ∀ {T ν μ a b : ℝ}, 0 ≤ a → d ≤ b-a → b ≤ T → T ≤ H₀ → κ ≤ ν → κ ≤ μ →
      ∀ {y : H Ω} {G : ℝ → H Ω} (v : EnergyVelocity Ω μ T y G),
      MemLp G 2 (volume.restrict (Icc 0 T)) → ‖v.U a‖^2 ≤ E → cost G a T ≤ R →
      ∀ {x : H Ω} {F : ℝ → H Ω} (u : EnergyVelocity Ω ν T x F),
      MemLp F 2 (volume.restrict (Icc 0 T)) →
      ∃ s ∈ Ioo a b, ∃ j k : X Ω, val Ω j = u.U s ∧ val Ω k = v.U s ∧
        ‖curl Ω k‖^2 ≤ B ∧ ‖curl Ω j-curl Ω k‖^2 ≤
          C * (‖u.U a-v.U a‖^2 + cost (F-G) a T + (ν-μ)^2) := by
  obtain ⟨B,hB,C,hC,h⟩ := selection dom hκ H₀ hd hE hR
  refine ⟨B,hB,C,hC,?_⟩
  intro T ν μ a b ha hab hb hH hν hμ y G v hg hy hr x F u hf
  have ht := hab.trans (sub_le_sub_right hb a)
  have hat := (sub_nonneg.mp (hd.le.trans ht))
  obtain ⟨p,hp,_⟩ := u.restart dom hf ⟨ha,hat⟩
  obtain ⟨q,hq,_⟩ := v.restart dom hg ⟨ha,hat⟩
  have hG : cost (fun t => G (a+t)) 0 (T-a) ≤ R := (shifted_cost G hat).trans_le hr
  obtain ⟨s,hs,hu,hv,h₁,h₂⟩ := h ht ((sub_le_self _ ha).trans hH) hν hμ q
    (shifted_mem ha hg) hy hG p (shifted_mem ha hf)
  rw [hp] at hu
  rw [hq] at hv
  rw [penalty_shift _ _ F G hat] at h₂
  exact ⟨a+s,⟨lt_add_of_pos_right _ ((half_pos hd).trans hs.1),
    by linarith only [hs.2,hab]⟩,p.w s,q.w s,hu,hv,h₁,h₂⟩

/-- The velocity stability estimate on an arbitrary interval [a,T].
The constant is independent of a, both viscosities and both trajectories. -/
theorem well_diff (dom : Domain Ω Γ) (hκ : 0 < κ) (H₀ : ℝ)
    (hE : 0 ≤ E) (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ {T ν μ a : ℝ}, 0 ≤ a → a < T → T ≤ H₀ → κ ≤ ν → κ ≤ μ →
      ∀ {y : H Ω} {G : ℝ → H Ω} (v : EnergyVelocity Ω μ T y G),
      MemLp G 2 (volume.restrict (Icc 0 T)) → ‖v.U a‖^2 ≤ E → cost G a T ≤ R →
      ∀ {x : H Ω} {F : ℝ → H Ω} (u : EnergyVelocity Ω ν T x F),
      MemLp F 2 (volume.restrict (Icc 0 T)) →
      (⨆ t : Icc a T, ‖u.U t-v.U t‖^2) + (∫ t in Icc a T, ‖u.w t-v.w t‖^2) ≤
        C * (‖u.U a-v.U a‖^2 + cost (F-G) a T + (ν-μ)^2) := by
  obtain ⟨C,hC,h⟩ := energy_stability dom hκ H₀ hE hR
  refine ⟨C,hC,?_⟩
  intro T ν μ a ha hat hH hν hμ y G v hg hy hr x F u hf
  obtain ⟨p,hp,hw⟩ := u.restart dom hf ⟨ha,hat.le⟩
  obtain ⟨q,hq,hz⟩ := v.restart dom hg ⟨ha,hat.le⟩
  have hG : cost (fun t => G (a+t)) 0 (T-a) ≤ R := (shifted_cost G hat.le).trans_le hr
  have he := h (sub_pos.mpr hat) ((sub_le_self _ ha).trans hH) hν hμ q
    (shifted_mem ha hg) hy hG p (shifted_mem ha hf)
  rw [penalty_shift _ _ F G hat.le,hw,hz,hp,hq] at he
  have hint : (∫ t in Icc 0 (T-a), ‖u.w (a+t)-v.w (a+t)‖^2) =
      ∫ t in Icc a T, ‖u.w t-v.w t‖^2 := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (sub_nonneg.mpr hat.le),
      intervalIntegral.integral_comp_add_left (fun t => ‖u.w t-v.w t‖^2) a,add_zero,add_sub_cancel,
      intervalIntegral.integral_of_le hat.le,← integral_Icc_eq_integral_Ioc]
  rw [hint] at he
  let : Nonempty (Icc a T) := ⟨⟨a,left_mem_Icc.mpr hat.le⟩⟩
  have hb : BddAbove (Set.range (fun t : Icc (0:ℝ) (T-a) => ‖u.U (a+t)-v.U (a+t)‖^2)) := by
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (u.continuous.sub v.continuous)
    refine ⟨M^2,?_⟩
    rintro _ ⟨t,rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (hM _ ⟨add_nonneg ha t.property.1,
      by linarith only [t.property.2]⟩) 2
  refine le_trans (add_le_add ?_ le_rfl) he
  apply ciSup_le
  intro t
  have ht : t.val-a ∈ Icc 0 (T-a) := ⟨sub_nonneg.mpr t.property.1,sub_le_sub_right t.property.2 _⟩
  simpa only [add_sub_cancel] using le_ciSup hb (⟨t.val-a,ht⟩ : Icc (0:ℝ) (T-a))

end SingleControl.Theorems.IntegratedCurl
