module
public import SingleControl.WavePacketPath
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Local inverses on bounded trajectories

For one smooth autonomous field we construct a continuous injective inverse
endpoint map agreeing with **all** trajectories staying in a prescribed ball.
The truncation outside this ball is auxiliary and will never be used to
produce a leg of a route.
-/
@[expose] public noncomputable section
namespace SingleControl.PacketCut

open Set Metric Filter
open scoped NNReal ContDiff Topology

variable {X : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0} {M T : ℝ}
    {u v : ℝ → ℝ × ℝ}

theorem reflect_deriv {t : ℝ} (h : HasDerivAt u (X (u (T-t))) (T-t)) :
    HasDerivAt (fun s => u (T-s)) (-X (u (T-t))) t := by
  have hp : HasDerivAt (fun s : ℝ => T-s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub T
  simpa only [Function.comp_def,neg_one_smul] using h.scomp t hp

theorem path_distance (hk : LipschitzWith K X)
    (hu : ∀ t ∈ Icc (0:ℝ) T, HasDerivAt u (X (u t)) t)
    (hv : ∀ t ∈ Icc (0:ℝ) T, HasDerivAt v (X (v t)) t)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    dist (u t) (v t) ≤ dist (u 0) (v 0) * Real.exp (K * T) := by
  have h := dist_le_of_trajectories_ODE (v := fun _ => X) (fun _ => hk)
    (HasDerivAt.continuousOn hu)
    (fun s hs => (hu s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (HasDerivAt.continuousOn hv)
    (fun s hs => (hv s (Ico_subset_Icc_self hs)).hasDerivWithinAt) le_rfl t ht
  rw [sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)) dist_nonneg)

/-- A bounded Lipschitz field has an injective continuous endpoint operator. -/
theorem unit_endpoint (hk : LipschitzWith K X) (hm : 0 ≤ M) (hb : ∀ z, ‖X z‖ ≤ M) :
    ∃ F : ℝ × ℝ → ℝ × ℝ, Continuous F ∧ Function.Injective F ∧
      ∀ u : ℝ → ℝ × ℝ, (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (X (u t)) t) → F (u 0) = u 1 := by
  let L : ℝ≥0 := ⟨M,hm⟩
  let A : ℝ≥0 := ⟨M * 2,by positivity⟩
  let t₀ : Icc (-(2:ℝ)) 2 := ⟨0,by constructor <;> linarith⟩
  have ex (z : ℝ × ℝ) : ∃ u : ℝ → ℝ × ℝ, u 0 = z ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (X (u t)) t := by
    have hp : IsPicardLindelof (fun _ => X) t₀ z A 0 L K := by
      apply IsPicardLindelof.of_time_independent (fun x _ => hb x) hk.lipschitzOnWith
      change M * max (2-0) (0 - -2) ≤ M*2 - 0
      simp
    obtain ⟨u,h₀,hu⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨u,h₀,fun t ht => ?_⟩
    have h₁ : -2 < t := by linarith [ht.1]
    have h₂ : t < 2 := by linarith [ht.2]
    exact (hu t ⟨h₁.le,h₂.le⟩).hasDerivAt (Icc_mem_nhds h₁ h₂)
  choose f h₀ hf using ex
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  refine ⟨fun z => f z 1,?_,?_,?_⟩
  · suffices LipschitzWith ⟨Real.exp (K*1), (Real.exp_pos _).le⟩ (fun z => f z 1)
      from this.continuous
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (f x 1) (f y 1) ≤ Real.exp (K*1) * dist x y
    rw [mul_comm]
    simpa only [h₀] using path_distance hk (hf x) (hf y) 1 h1
  · intro x y he
    have h := ODE_solution_unique_of_mem_Icc_left
      (s := fun _ => univ) (v := fun _ => X) (fun _ _ => hk.lipschitzOnWith)
      (HasDerivAt.continuousOn (hf x))
      (fun s hs => (hf x s (Ioc_subset_Icc_self hs)).hasDerivWithinAt)
      (fun _ _ => mem_univ _) (HasDerivAt.continuousOn (hf y))
      (fun s hs => (hf y s (Ioc_subset_Icc_self hs)).hasDerivWithinAt)
      (fun _ _ => mem_univ _) he h0
    simpa only [h₀] using h
  · intro u hu
    simpa only [h₀,dist_self,zero_mul,dist_le_zero] using path_distance hk (hf (u 0)) hu 1 h1

/-- Clip the arguments separately in the two lift coordinates. -/
theorem clip_velocity (h : ContDiff ℝ ∞ X) (hm : 0 ≤ M) :
    ∃ (Y : ℝ × ℝ → ℝ × ℝ) (K : ℝ≥0) (B : ℝ), LipschitzWith K Y ∧ 0 ≤ B ∧
      (∀ z, ‖Y z‖ ≤ B) ∧ ∀ z, ‖z‖ ≤ M → Y z = X z := by
  let C := closedBall (0 : ℝ × ℝ) M
  have hC : IsCompact C := isCompact_closedBall _ _
  obtain ⟨L,hL⟩ := h.contDiffOn.exists_lipschitzOnWith (by simp) (convex_closedBall _ _) hC
  obtain ⟨B,hB⟩ := hC.exists_bound_of_continuousOn h.continuous.continuousOn
  have ha : -M ≤ M := by linarith
  let p := projIcc (-M) M ha
  let q (z : ℝ × ℝ) : ℝ × ℝ := (p z.1, p z.2)
  have hq (z) : q z ∈ C := by
    unfold C
    rw [mem_closedBall_zero_iff,Prod.norm_def,max_le_iff]
    exact ⟨by rw [Real.norm_eq_abs]; exact abs_le.mpr (p z.1).2,
      by rw [Real.norm_eq_abs]; exact abs_le.mpr (p z.2).2⟩
  refine ⟨X ∘ q,L,B,?_,(norm_nonneg _).trans (hB _ (hq 0)),fun z => hB _ (hq z),?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have hp (x y : ℝ) : dist (p x).val (p y).val ≤ dist x y := by
      simpa [p,Subtype.dist_eq] using (LipschitzWith.projIcc ha).dist_le_mul x y
    apply (hL.dist_le_mul _ (hq x) _ (hq y)).trans
    apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
    rw [Prod.dist_eq,Prod.dist_eq]
    exact max_le_max (hp _ _) (hp _ _)
  · intro z hz
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hz
    simp only [Function.comp_apply,q,p,projIcc_of_mem ha (abs_le.mp hz.1),
      projIcc_of_mem ha (abs_le.mp hz.2)]

theorem inverse_endpoint (h : ContDiff ℝ ∞ X) (hm : 0 ≤ M) :
    ∃ F : ℝ × ℝ → ℝ × ℝ, Continuous F ∧ Function.Injective F ∧
      ∀ u : ℝ → ℝ × ℝ, (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (X (u t)) t) →
        (∀ t ∈ Icc (0:ℝ) 1, ‖u t‖ ≤ M) → F (u 1) = u 0 := by
  obtain ⟨Y,K,B,hk,hb,hB,he⟩ := clip_velocity h hm
  obtain ⟨F,hF,hi,hf⟩ := unit_endpoint hk.neg hb (fun x => by simpa using hB x)
  refine ⟨F,hF,hi,fun u hu hc => ?_⟩
  have hv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s => u (1-s)) ((-Y) (u (1-t))) t := by
    have ht' : 1-t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [Pi.neg_apply, he _ (hc _ ht')]
    exact reflect_deriv (hu _ ht')
  simpa only [sub_zero,sub_self] using hf _ hv

end SingleControl.PacketCut
