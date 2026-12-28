module

public import SingleControl.CollarClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A uniform Grönwall bound on every safe prefix of a physical leg
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 980000

open WavePacket WavePacket.Word Real SingleControl.Cone.Rough

variable {L R δ h d : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {z : Scale L} {l : Leg U}

variable {P : Projection w z f R} {A : Action w f Ω} {x₀ x y : Plane} {r K C t : ℝ}

/-- The first error measures total physical motion from the point at which
the slow variables were frozen. The second is the error in lifted coordinates. -/
structure Close (P : Projection w z f R) (h : ℝ) (x₀ : Plane) (C : ℝ) (x y : Plane) : Prop where
  physical : dist x x₀ ≤ C*h
  scaled : dist (P.scaled h x) y ≤ C*h

theorem Close.mono {D : ℝ} (e : Close P h x₀ C x y) (hh : 0 < h) (he : C ≤ D) :
    Close P h x₀ D x y :=
  ⟨e.physical.trans (mul_le_mul_of_nonneg_right he hh.le),
   e.scaled.trans (mul_le_mul_of_nonneg_right he hh.le)⟩

def cost (K C : ℝ) := K + K*(K+C)

def growth (K C : ℝ) := max (K+C) (gronwallBound C K (cost K C) 1)

theorem grow (hK : 0 ≤ K) (C : ℝ) : C ≤ growth K C :=
  (le_add_of_nonneg_left hK).trans (le_max_left _ _)

theorem gronwall_scale (K C h : ℝ) :
    gronwallBound (C*h) K (cost K C*h) 1 = gronwallBound C K (cost K C) 1 * h := by
  unfold gronwallBound
  split <;> ring

namespace Suitable
variable (a : Suitable P h K l A) (hh : 0 < h) (hK : 0 ≤ K) (hC : 0 ≤ C)
  (hr : |r| ≤ 1) (hx : Close P h x₀ C x y)

include a hh hK hr hx in
theorem displacement (ht : t ∈ Icc (0:ℝ) 1) (hs : ∀ v ∈ Ico 0 t, A.path r x v ∈ Ω) :
    dist (A.path r x t) x₀ ≤ (K+C)*h := by
  rw [add_mul]
  exact (dist_triangle _ x _).trans
    (add_le_add (A.travel hr ht hh hK (fun v hv => a.speed _ (hs v hv))) hx.physical)

include a hh hK hr in
theorem drift (b : Band f Ω E δ R) (hx₀ : x₀ ∈ Ω)
    (ho : x ∈ Ω) (hc : x ∈ shell f (R/4)) (hd : dist x x₀ ≤ (K+C)*h) (hy : 0 ≤ y.2) :
    ‖r • P.rate h A.flow.Z x - r • l.velocity (P.B x₀) y‖ ≤
      K*‖P.scaled h x - y‖ + cost K C*h := by
  have hs := ((P.side b hh hc).mp ho).le
  rw [← dist_eq_norm]
  refine (dist_smul_le _ _ _).trans ((mul_le_of_le_one_left dist_nonneg
    (by rwa [Real.norm_eq_abs])).trans ?_)
  refine (dist_triangle _ (P.localModel l h x) _).trans ?_
  apply le_trans (add_le_add (show dist _ _ ≤ K*h from by
    rw [dist_eq_norm];exact a.wave _ ho hc) (a.stable _ ho _ hx₀ _ _ hs hy))
  rw [← dist_eq_norm]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left hd _) hK) _).trans_eq
    (by unfold cost; ring)

include a hh hK hC hr in
theorem before_exit (b : Band f Ω E δ R) (hx₀ : x₀ ∈ Ω) {u : ℝ → Plane}
    (hu : ∀ v ∈ Icc (0:ℝ) 1, HasDerivAt u (r • l.velocity (P.B x₀) (u v)) v)
    (hd : ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ (u v).2)
    (h₀ : Close P h x₀ C x (u 0)) (ht : t ∈ Icc (0:ℝ) 1)
    (hs : ∀ v ∈ Ico 0 t, A.path r x v ∈ Ω ∩ shell f (R/4)) :
    Close P h x₀ (growth K C) (A.path r x t) (u t) := by
  have hm (v : ℝ) (hv : v ∈ Icc 0 t) : v ∈ Icc (0:ℝ) 1 := ⟨hv.1,hv.2.trans ht.2⟩
  have hg (v : ℝ) (hv : v ∈ Icc 0 t) :=
    a.displacement hh hK hr h₀ (hm v hv) (fun k hk => (hs k ⟨hk.1,hk.2.trans_le hv.2⟩).1)
  refine ⟨(hg t (right_mem_Icc.mpr ht.1)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le),?_⟩
  let g := fun v => P.scaled h (A.path r x v) - u v
  let g' := fun v => r • P.rate h A.flow.Z (A.path r x v) - r • l.velocity (P.B x₀) (u v)
  have hdg (v : ℝ) (hv : v ∈ Icc 0 t) : HasDerivAt g (g' v) v :=
    (A.scaled_deriv P h r x v).sub (hu v (hm v hv))
  have hb (v : ℝ) (hv : v ∈ Ico 0 t) : ‖g' v‖ ≤ K*‖g v‖ + cost K C*h :=
    a.drift hh hK hr b hx₀ (hs v hv).1 (hs v hv).2 (hg v (Ico_subset_Icc_self hv))
      (hd v (hm _ (Ico_subset_Icc_self hv)))
  have he : ‖g 0‖ ≤ C*h := by
    rw [show g 0 = P.scaled h x - u 0 by simp [g,A.start],← dist_eq_norm]
    exact h₀.scaled
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun v hv => (hdg v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hdg v (Ico_subset_Icc_self hv)).hasDerivWithinAt)
    he hb t (right_mem_Icc.mpr ht.1)
  rw [sub_zero] at hgr
  rw [dist_eq_norm]
  refine hgr.trans ((gronwallBound_mono (by positivity)
    (by unfold cost; positivity) hK ht.2).trans ?_)
  rw [gronwall_scale]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le

end Suitable
end SingleControl.CollarWave
