module
public import SingleControl.PacketCutHamPatch
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! # Straight transport and confinement of all trajectories -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open Set Real Metric WavePacket WavePacket.Word
open scoped ContDiff

variable {v z : ℝ × ℝ} {u : ℝ → ℝ × ℝ} {A d R c T : ℝ} {H : Ham}

/-- A translation uses the Hamiltonian v₂ x − v₁ D, including the minus
sign from the angular component of the Hamiltonian field. -/
theorem translation {S O : Set (ℝ × ℝ)} (hA : A < π) (hs : IsCompact S)
    (ho : IsClosed O) (ho' : ∀ z ∈ O, |z.1| < π) (v : ℝ × ℝ)
    (hin : ∀ z ∈ S, ∀ s ∈ Icc (0:ℝ) 1, z + s • v ∈ patch A d R ∧ z + s • v ∉ O) :
    ∃ H : Ham, Localized H A d R ∧
      (∀ z ∈ S, ∀ m : ℤ, ∀ s ∈ Icc (0:ℝ) 1, field H (z + turn m + s • v) = v) ∧
      (∀ z ∈ O, ∀ m : ℤ, field H (z + turn m) = 0) := by
  let F : Ham := fun x D => v.2*x - v.1*D
  have hf : Smooth F :=
    (contDiff_const.mul contDiff_fst).sub (contDiff_const.mul contDiff_snd)
  have hv (z : ℝ × ℝ) : field F z = v := by
    have hx : HasDerivAt (fun x => F x z.2) v.2 z.1 := by
      simpa only [mul_one] using (((hasDerivAt_id' z.1).const_mul v.2).sub_const (v.1*z.2))
    have hd : HasDerivAt (F z.1) (-v.1) z.2 := by
      simpa using (((hasDerivAt_id' z.2).const_mul v.1).const_sub (v.2*z.1))
    simp only [field,dd,dx,hx.deriv,hd.deriv,neg_neg,Prod.mk.eta]
  let sweep := fun p : (ℝ × ℝ) × ℝ => p.1 + p.2 • v
  have hk := (hs.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).image
    (show Continuous sweep from continuous_fst.add (continuous_snd.smul continuous_const))
  have hi : sweep '' (S ×ˢ Icc (0:ℝ) 1) ⊆ patch A d R \ O := by
    rintro _ ⟨⟨z,s⟩,⟨hz,ht⟩,rfl⟩
    exact hin z hz s ht
  obtain ⟨H,hl,hk',ho''⟩ := localize hA hk ho ho' hi F hf
  refine ⟨H,hl,?_,ho''⟩
  intro z hz m s ht
  rw [add_right_comm]
  exact (hk' _ ⟨(z,s),⟨hz,ht⟩,rfl⟩ m).trans (hv _)

/-- Compare paths from time zero, allowing the test curve to be an
integral curve only up to the desired terminal time. -/
theorem compare_path {w : ℝ → ℝ × ℝ} (hs : Smooth H) (he : u 0 = w 0)
    (hd : ∀ s, HasDerivAt u (field H (u s)) s)
    (hw : ∀ s ∈ Icc (0:ℝ) T, HasDerivAt w (field H (w s)) s) :
    EqOn u w (Icc (0:ℝ) T) := by
  have hu' : ContinuousOn u (Icc 0 T) := HasDerivAt.continuousOn (fun s _ => hd s)
  have hw' : ContinuousOn w (Icc 0 T) := HasDerivAt.continuousOn hw
  obtain ⟨a,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn hu'
  obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hw'
  let C := closedBall (0 : ℝ × ℝ) (max a b)
  obtain ⟨L,hL⟩ := hs.field_smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : ℝ × ℝ) (max a b)) (isCompact_closedBall _ _)
  apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => field H) (s := fun _ => C)
    (fun _ _ => hL) hu' (fun s _ => (hd s).hasDerivWithinAt) ?_ hw'
    (fun s h => (hw s (Ico_subset_Icc_self h)).hasDerivWithinAt) ?_ he
  · exact fun s h => mem_closedBall_zero_iff.mpr
      ((ha s (Ico_subset_Icc_self h)).trans (le_max_left _ _))
  · exact fun s h => mem_closedBall_zero_iff.mpr
      ((hb s (Ico_subset_Icc_self h)).trans (le_max_right _ _))

theorem translate_path (hs : Smooth H) (he : u 0 = z)
    (hd : ∀ s, HasDerivAt u (field H (u s)) s)
    (hf : ∀ s ∈ Icc (0:ℝ) T, field H (z + s • v) = v) :
    ∀ s ∈ Icc (0:ℝ) T, u s = z + s • v := by
  have hc : EqOn u (fun s => z + s • v) (Icc (0:ℝ) T) := by
    apply compare_path hs (by simpa using he) hd
    intro s ht
    rw [hf s ht]
    simpa using (((hasDerivAt_id' s).smul_const v).const_add z)
  exact fun _ ht => hc ht

theorem arrive (hs : Smooth H) (ht : 0 < T) (he : u 0 = z)
    (hd : ∀ s, HasDerivAt u (field H (u s)) s)
    (hf : ∀ s ∈ Icc (0:ℝ) T, field H (z + s • v) = v) :
    u T = z + T • v :=
  translate_path hs he hd hf T (right_mem_Icc.mpr ht.le)

theorem stationary (hs : Smooth H) (hu : ∀ s, HasDerivAt u (c • field H (u s)) s)
    (hz : field H (u 0) = 0) (s : ℝ) : u s = u 0 := by
  let X := fun z => c • field H z
  have hx : ContDiff ℝ ∞ X := (contDiff_const (c := c)).smul hs.field_smooth
  have he (t : ℝ) : HasDerivAt (fun _ => u 0) (X (u 0)) t := by
    simp only [X,hz,smul_zero]
    exact hasDerivAt_const _ _
  have ht : (0:ℝ) < |s|+1 := by linarith [abs_nonneg s]
  exact WavePacket.Path.unique (v := fun _ => u 0) hx
    (show (0:ℝ) ∈ Ioo (-(|s|+1)) (|s|+1) from ⟨neg_lt_zero.mpr ht,ht⟩)
    (fun t _ => hu t) (fun t _ => he t) rfl
    (show s ∈ Icc (-(|s|+1)) (|s|+1) from abs_le.mp (by linarith))

/-- A nonconstant orbit always stays in its initial translate of the patch.
In particular support clearance is independent of the core and the obstacles. -/
theorem confines (hl : Localized H A d R) (ha : A < π)
    (hu : ∀ s, HasDerivAt u (c • field H (u s)) s) :
    (∀ s, u s = u 0) ∨ ∃ m : ℤ, ∀ s, u s - turn m ∈ patch A d R := by
  by_cases h : field H (u 0) = 0
  · exact Or.inl (stationary hl.smooth hu h)
  have hx : ContDiff ℝ ∞ (fun z => c • field H z) := (contDiff_const (c := c)).smul hl.smooth.field_smooth
  have inside (s : ℝ) : ∃ n : ℤ, u s - turn n ∈ patch A d R := by
    by_contra! hn
    have he := WavePacket.Path.fixed (s := s) hx hu (by rw [hl.off _ hn,smul_zero])
    exact h (by rw [he,hl.off _ hn])
  obtain ⟨m,hm⟩ := inside 0
  right
  refine ⟨m,fun s => ?_⟩
  have hc : Continuous (fun t => |(u t - turn m).1|) :=
    ((continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt).sub continuous_const).fst.abs
  have ht : |(u s - turn m).1| < A := by
    by_contra! h'
    obtain ⟨t,ht⟩ := intermediate_value_univ 0 s hc
      (show A ∈ Icc |(u 0 - turn m).1| |(u s - turn m).1| from ⟨hm.1.le,h'⟩)
    obtain ⟨n,hn⟩ := inside t
    change |(u t - turn m).1| = A at ht
    have he : n = m := near_turn_unique hn.1 (by rw [ht]; linarith)
    exact (ne_of_lt hn.1) (by rw [he]; exact ht)
  obtain ⟨n,hn⟩ := inside s
  rwa [near_turn_unique ht (show |(u s - turn n).1| < 2*π-A by linarith [hn.1])]

theorem excursion (hl : Localized H A d R) (ha : A < π) (hd : 0 < d) (hr : R ≤ 2)
    (hu : ∀ s, HasDerivAt u (c • field H (u s)) s) (s : ℝ) :
    dist (u s) (u 0) ≤ 10 := by
  rcases confines hl ha hu with h | ⟨m,h⟩
  · rw [h s,dist_self]
    norm_num
  have hb (t : ℝ) : ‖u t - turn m‖ ≤ 5 := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (hd.trans (h t).2.1)]
    exact max_le (by linarith [(h t).1,pi_lt_four]) (by linarith [(h t).2.2])
  rw [← dist_sub_right _ _ (turn m)]
  exact (dist_le_norm_add_norm _ _).trans (by linarith [hb s,hb 0])

end SingleControl.PacketCut
