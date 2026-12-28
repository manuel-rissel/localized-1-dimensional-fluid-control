module
public import SingleControl.PacketCutInverseRoute
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pullback and reflection of every interval of a tracking mesh -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut

open WavePacket WavePacket.Word Set Metric Filter
open scoped NNReal ContDiff Topology

variable {U : Set ℝ} {b : ℝ × ℝ} {W : List (Leg U)}
    {T M δ η ε κ r : ℝ} {n : ℕ} {u v : ℝ → ℝ × ℝ}

theorem mesh_slot (ht : 0 < T) (i : ℕ) (hi : i < n) :
    (i:ℝ)*(T/n) ≤ ((i+1:ℕ):ℝ)*(T/n) ∧
    Icc ((i:ℝ)*(T/n)) (((i+1:ℕ):ℝ)*(T/n)) ⊆ Icc (0:ℝ) T := by
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  have he : (n:ℝ)*(T/n) = T := mul_div_cancel₀ T (by positivity)
  refine ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (by positivity),
    Icc_subset_Icc (by positivity) ?_⟩
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : ((i+1:ℕ):ℝ) ≤ n)
    (by positivity : 0 ≤ T / (n:ℝ))).trans_eq he

theorem reflect_slot (_ht : 0 < T) (i : ℕ) (hi : i < n) (s : ℝ)
    (hs : s ∈ Icc ((i:ℝ)*(T/n)) (((i+1:ℕ):ℝ)*(T/n))) :
    T-s ∈ Icc (((n-(i+1):ℕ):ℝ)*(T/n)) (((n-(i+1)+1:ℕ):ℝ)*(T/n)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  have he : (n:ℝ)*(T/n) = T := mul_div_cancel₀ T (by positivity)
  rw [Nat.cast_succ,Nat.cast_sub hi,Nat.cast_succ]
  rw [Nat.cast_succ] at hs
  constructor <;> linarith [hs.1,hs.2]

def intervalTube (v : ℝ → ℝ × ℝ) (T δ κ : ℝ) (n i : ℕ) : Set (ℝ × ℝ) :=
  {y | κ/2 < y.2 ∧ ∀ t ∈ Icc (i*(T/n)) ((i+1:ℕ)*(T/n)), dist y (v t) < δ}

/-- The same function inverts all forward trajectories in the bounded tube,
including those with different starting points. -/
theorem mesh_pullback (W : List (Leg U)) (b : ℝ × ℝ) (n : ℕ) (ht : 0 < T)
    (hm : 0 ≤ M) (hd : 0 < δ) :
    ∃ F : ℝ × ℝ → ℝ × ℝ, Continuous F ∧ Function.Injective F ∧
      ∀ v : ℝ → ℝ × ℝ, (∀ t ∈ Icc (0:ℝ) T, ‖v t‖ ≤ M) →
      ∀ κ : ℝ, ∀ p : ℕ → ℝ × ℝ,
        (∀ i < n, Route b (intervalTube v T δ κ n i) W (p i) (p (i+1))) → F (p n) = p 0 := by
  obtain ⟨G,hG,hi,hg⟩ := route_pullback b (add_nonneg hd.le hm) W
  refine ⟨G^[n],hG.iterate n,hi.iterate n,?_⟩
  intro v hv κ p hp
  suffices ∀ j ≤ n, G^[j] (p j) = p 0 from this n le_rfl
  intro j hj
  induction j with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, hg _ _ _ _ (hp i hj)]
    · exact ih (Nat.le_of_succ_le hj)
    intro z hz
    obtain ⟨hslot,hs⟩ := mesh_slot ht i hj
    have hd' := hz.2 _ (left_mem_Icc.mpr hslot)
    rw [dist_eq_norm] at hd'
    exact (norm_le_norm_sub_add _ _).trans
      (add_le_add hd'.le (hv _ (hs (left_mem_Icc.mpr hslot))))

/-- If the entire small ball of possible endpoints pulls away from the
boundary of the trial ball and one endpoint pulls to its centre, then the
central endpoint itself pulls into the trial ball. -/
theorem pullback_inside {F : ℝ × ℝ → ℝ × ℝ} {z c y : ℝ × ℝ}
    (hf : Continuous F) (hr : 0 < r) (hy : dist y z < δ) (he : F y = c)
    (ha : ∀ q, dist q z < δ → dist (F q) c ≤ r → dist (F q) c < r) :
    dist (F z) c < r := by
  by_contra! hz
  have hd := dist_nonneg.trans_lt hy
  have hφ : Continuous (fun q => dist (F q) c) := hf.dist continuous_const
  obtain ⟨q,hq,hq'⟩ := (convex_ball z δ).isPreconnected.intermediate_value
    (mem_ball.mpr hy) (mem_ball_self hd) hφ.continuousOn
    (show r ∈ Icc (dist (F y) c) (dist (F z) c) from ⟨by rw [he,dist_self]; exact hr.le,hz⟩)
  exact (ha q (mem_ball.mp hq) hq'.le).ne hq'

theorem reflect_tracks (ht : 0 < T) (hd : 0 < δ) (he : δ + η < min ε (κ/2))
    (hc : ∀ s ∈ Icc (0:ℝ) T, κ ≤ (u s).2)
    (hclose : ∀ s ∈ Icc (0:ℝ) T, dist (v (T-s)) (u s) ≤ η)
    {p : ℕ → ℝ × ℝ} {κ' : ℝ} (hp : p 0 = v 0) (hp' : p n = u 0)
    (hw : ∀ i < n, Route b (intervalTube v T δ κ' n i) W (p i) (p (i+1))) :
    TracksPath b (inverse W) T ε κ n u := by
  obtain ⟨hε,hκ⟩ := lt_min_iff.mp he
  refine ⟨fun i => p (n-i),by simpa using hp',?_,?_⟩
  · have hT := hclose T (right_mem_Icc.mpr ht.le)
    rw [sub_self] at hT
    simpa only [Nat.sub_self,hp] using hT.trans_lt (by linarith : η < ε)
  intro i hi
  have h := reverse_route (hw (n-(i+1)) (by omega))
  rw [show n-(i+1)+1 = n-i by omega] at h
  have hsub : intervalTube v T δ κ' n (n-(i+1)) ⊆ intervalTube u T ε κ n i := by
    intro y hy
    obtain ⟨hl,hs⟩ := mesh_slot ht i hi
    have close (s : ℝ) (hs' : s ∈ Icc ((i:ℝ)*(T/n)) (((i+1:ℕ):ℝ)*(T/n))) :
        dist y (u s) < δ + η :=
      (dist_triangle y (v (T-s)) (u s)).trans_lt (add_lt_add_of_lt_of_le
        (hy.2 _ (reflect_slot ht i hi s hs')) (hclose _ (hs hs')))
    refine ⟨?_,fun s hs' => (close s hs').trans hε⟩
    have h' := (close _ (left_mem_Icc.mpr hl)).trans hκ
    rw [Prod.dist_eq,max_lt_iff] at h'
    have hv := h'.2
    rw [Real.dist_eq,abs_lt] at hv
    linarith [hc _ (hs (left_mem_Icc.mpr hl)),hv.1]
  suffices ∀ {x z}, Route b (intervalTube v T δ κ' n (n-(i+1))) (inverse W) x z →
      Route b (intervalTube u T ε κ n i) (inverse W) x z from this h
  intro x z hr
  generalize hwi : inverse W = L at hr ⊢
  clear hwi
  induction hr with
  | nil hx => exact .nil (hsub hx)
  | leg l u hu hc => exact .leg l u hu (fun t ht => hsub (hc _ ht))
  | append _ _ ih ik => exact ih.append ik

end SingleControl.PacketCut
