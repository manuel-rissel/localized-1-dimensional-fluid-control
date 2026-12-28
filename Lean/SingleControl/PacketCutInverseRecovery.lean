module
public import SingleControl.PacketCutInverseMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Existence and tracking of the inverse of a prescribed list

Only forward estimates on a slightly larger set of initial conditions
are needed. The loss in accuracy depends on the target flow, not on the
Lipschitz constants of the long elementary list.
-/
@[expose] public noncomputable section
namespace SingleControl.PacketCut

open WavePacket WavePacket.Word Set Metric Filter
open scoped NNReal ContDiff Topology

variable {U : Set ℝ} {b : ℝ × ℝ} {W : List (Leg U)} {X : ℝ × ℝ → ℝ × ℝ}
    {K : ℝ≥0} {T M δ ε κ κ' : ℝ} {n : ℕ} {u v : ℝ → ℝ × ℝ}

/-- The reverse of every target path whose forward simulation nearly
hits the prescribed point stays uniformly near the desired inverse path. -/
theorem compare_reflection (hk : LipschitzWith K X)
    (hu : ∀ t : ℝ, HasDerivAt u (-X (u t)) t)
    (hv : ∀ t : ℝ, HasDerivAt v (X (v t)) t)
    {y : ℝ × ℝ} (hy : dist y (u 0) < δ) (he : dist y (v T) < δ) :
    ∀ s ∈ Icc (0:ℝ) T, dist (v (T-s)) (u s) ≤ (δ+δ) * Real.exp (K * T) := by
  have h₀ : dist (v T) (u 0) ≤ δ+δ :=
    (dist_triangle _ y _).trans (add_le_add (by rw [dist_comm]; exact he.le) hy.le)
  intro s hs
  have hv' (t : ℝ) (_ : t ∈ Icc (0:ℝ) T) :
      HasDerivAt (fun r => v (T-r)) ((-X) (v (T-t))) t := reflect_deriv (hv _)
  have h := path_distance hk.neg hv' (fun t _ => hu t) s hs
  rw [sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le)

/-- Invert the chosen list at a *specified* incident point. A continuous
auxiliary pullback and the intermediate value theorem show that a forward
execution hits this point exactly. The route is obtained by reversing
that genuine execution. -/
theorem inverse_tracking (hk : LipschitzWith K X)
    (hm : 0 ≤ M) (hb : ∀ z, ‖X z‖ ≤ M) (ht : 0 < T) (hd : 0 < δ) (hκ : 0 < κ)
    (he : δ + (δ+δ) * Real.exp (K*T) < min ε (κ/2))
    (hu : ∀ t : ℝ, HasDerivAt u (-X (u t)) t)
    (hc : ∀ s ∈ Icc (0:ℝ) T, κ ≤ (u s).2)
    (hw : ∀ x : ℝ × ℝ, κ/2 ≤ x.2 → ∃ v : ℝ → ℝ × ℝ, v 0 = x ∧
        (∀ t, HasDerivAt v (X (v t)) t) ∧ TracksPath b W T δ κ' n v) :
    TracksPath b (inverse W) T ε κ n u := by
  let B := M*T + (κ/2 + ‖u T‖)
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨F,hF,hi,hf⟩ := mesh_pullback W b n ht hB hd
  have hT := right_mem_Icc.mpr ht.le
  have test (x : ℝ × ℝ) (hx : dist x (u T) ≤ κ/2) :
      ∃ (v : ℝ → ℝ × ℝ) (p : ℕ → ℝ × ℝ), v 0 = x ∧
        (∀ t, HasDerivAt v (X (v t)) t) ∧ p 0 = v 0 ∧ dist (p n) (v T) < δ ∧
        (∀ i < n, Route b (intervalTube v T δ κ' n i) W (p i) (p (i+1))) ∧ F (p n) = x := by
    have hx' : κ/2 ≤ x.2 := by
      have h₁ := hx
      rw [Prod.dist_eq,max_le_iff] at h₁
      have h₂ := h₁.2
      rw [Real.dist_eq,abs_le] at h₂
      linarith [h₂.1,hc T hT]
    obtain ⟨v,hv₀,hv,p,hp₀,hδ,hp⟩ := hw x hx'
    have hv' (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) : ‖v s‖ ≤ B := by
      have hm' := Path.travel hv hb s
      rw [abs_of_nonneg hs.1] at hm'
      apply (norm_le_norm_sub_add (v s) (v 0)).trans
      refine add_le_add (hm'.trans (mul_le_mul_of_nonneg_left hs.2 hm)) ?_
      rw [hv₀]
      rw [dist_eq_norm] at hx
      exact (norm_le_norm_sub_add x (u T)).trans (add_le_add hx le_rfl)
    exact ⟨v,p,hv₀,hv,hp₀,hδ,hp,(hf v hv' κ' p hp).trans (hp₀.trans hv₀)⟩
  have inside (q : ℝ × ℝ) (hq : dist q (u 0) < δ)
      (hq' : dist (F q) (u T) ≤ κ/2) : dist (F q) (u T) < κ/2 := by
    obtain ⟨v,p,hv₀,hv,_,hd',_,he'⟩ := test (F q) hq'
    rw [hi he'] at hd'
    have hs := compare_reflection hk hu hv hq hd' T hT
    rw [sub_self,hv₀] at hs
    linarith [(lt_min_iff.mp he).2]
  obtain ⟨v,p,hv₀,hv,_,hd',_,he'⟩ := test (u T) (by rw [dist_self]; positivity)
  have hev : v T = u 0 := by
    have hr (t : ℝ) (_ : t ∈ Icc (0:ℝ) T) :
        HasDerivAt (fun s => u (T-s)) (X (u (T-t))) t := by
      simpa only [Pi.neg_apply,neg_neg] using reflect_deriv (X := -X) (hu (T-t))
    have hdv := path_distance hk (fun t _ => hv t) hr T hT
    simpa only [sub_self,sub_zero,hv₀,dist_self,zero_mul,dist_le_zero] using hdv
  rw [hev] at hd'
  have pre := pullback_inside hF (half_pos hκ) hd' he' inside
  obtain ⟨w,q,_,hw',hq,hend,hrun,hend'⟩ := test (F (u 0)) pre.le
  have eq := hi hend'
  refine reflect_tracks ht hd he hc ?_ hq eq hrun
  exact compare_reflection hk hu hw' (by rw [eq,dist_self]; exact hd : dist (q n) (u 0) < δ) hend

end SingleControl.PacketCut
