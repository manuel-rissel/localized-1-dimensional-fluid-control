module
public import SingleControl.SignedBall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A quantitative backward walk outside the working height band -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.CollarWave SingleControl.Pulse.Cartesian
open WavePacket WavePacket.Word
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 600000

variable {Ω Γ E N : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {m : Cut.OutwardLift p Y}
  {r t ε δ h u d θ L R T A : ℝ} {f : Frame L} {U K H₀ I : Set ℝ}
  {B : Inlet.Band p t} {q : Window B U u} {F : Finset (Separate.Probe I)}
  {e : Persistent dom B F U} {a : Aligned f c θ} {b : CollarWave.Band f Ω E δ R}
  {W : List (Leg q.levels)} {x y : Plane}


theorem travel_times (dom : Domain Ω Γ) (p : Densities c) (P : Coeff I) (hT : 0 < T) :
    CollarWave.travel dom p (times T P) = CollarWave.travel dom p P * T := by
  induction P with
  | nil => simp [CollarWave.travel,times]
  | cons k P ih =>
    simp only [times,List.map_cons,CollarWave.travel,List.sum_cons,abs_mul,abs_of_pos hT] at ih ⊢
    rw [ih]
    ring

theorem off_wave (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (b : CollarWave.Band f Ω E δ R) {ρ : ℝ} (hρ : 0 < ρ)
    {W : List (Leg q.levels)} (hs : H₀ ⊆ q.levels) (hw : Covers W H₀) (hr : 0 < r) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ closure Ω, x ∉ inlet c → ¬ Incident B H₀ ρ x →
      let V := (W.map (q.run e a b h)).reverse
      (∀ v ∈ V, ∀ z ∈ frontier Ω, z ∈ ball x (r*h) → v.g.ψ z = 0) →
      Walk (-1) (closure Ω ∩ ball x (r*h)) V x (waves V x) := by
  let k := r/(W.length+1)
  have hk : 0 < k := by unfold k; positivity
  have hle : (W.length:ℝ)*k < r := by
    rw [show r = k*(W.length+1) from (div_mul_cancel₀ _ (by positivity)).symm]
    linarith
  filter_upwards [slow_program q e a b hρ hs hw hr hk,eventually_small] with h hu hh
  intro x hx hn hi V hv
  refine ball_walk dom (mul_nonneg hk.le hh.1.le) ?_ hx hv (hu x hx hn hi)
  simp only [V,List.length_reverse,List.length_map,dist_self,zero_add,← mul_assoc]
  exact mul_lt_mul_of_pos_right hle hh.1

theorem off_band {ρ : ℝ} (ht : Trimmed m N r) (hA : 0 < A)
    (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (b : CollarWave.Band f Ω E δ R) (hρ : 0 < ρ)
    {W : List (Leg q.levels)} (hs : H₀ ⊆ q.levels) (hw : Covers W H₀) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ Cut.initial m.flow (closure Ω) (A*h), x ∉ N →
      ¬ Incident B H₀ ρ x →
      ∃ y, Walk (-1) (inlet c)ᶜ (W.map (q.run e a b h)).reverse x y ∧ dist y x ≤ h ∧
        ∀ {J : Set ℝ} (P : Coeff J) (T : ℝ), 0 < T → CollarWave.travel dom p P * T ≤ r*A →
          CollarWave.traces dom p h (inlet c)ᶜ (times T P) y := by
  have hr := ht.1
  have hp : 0 < r*A := by positivity
  filter_upwards [ht.scale hA,off_wave q e a b hρ hs hw (lt_min hp zero_lt_one),eventually_small]
    with h hd hv hh
  intro x hx hn hi
  have hxd := hd x hx hn
  have hh' := hh.1
  have hbd : ∀ z, dist z x ≤ 2*(r*A)*h → z ∉ inlet c := by
    intro z hz hz'
    linarith [hxd z hz',dist_comm x z,show 0 < r*A*h by positivity]
  have hn' := hbd x (by rw [dist_self];positivity)
  have he : ball x (min (r*A) 1 * h) ⊆ (inlet c)ᶜ := by
    intro z hz
    apply hbd
    exact (mem_ball.mp hz).le.trans (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (by linarith : r*A ≤ 2*(r*A))) hh'.le)
  have hw' := hv x (Cut.initial_sub m.flow (mul_pos hA hh').le hx) hn' hi
    (fun v _ z hz hm => by
      have he' := (wave_weighted (a₀ := a) (B := B) (ho := isOpen_Ioo)
        (hi := q.sub.trans e.inside) b v).2.2 z hz
        (fun h' => he hm (image_mono Ioo_subset_Icc_self h'))
      exact neg_eq_zero.mp he')
  have hy := (mem_ball.mp hw'.ends.2.2).le
  refine ⟨_,hw'.mono (inter_subset_right.trans he),hy.trans ?_,?_⟩
  · exact mul_le_of_le_one_left hh'.le (min_le_right _ _)
  intro J P T hT hP
  apply traces_mono (traces_distance dom p (times T P) hh' _)
  intro z hz
  rw [Set.mem_ofPred_eq,travel_times dom p P hT] at hz
  apply hbd
  refine (dist_triangle _ _ _).trans ((add_le_add hz hy).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [min_le_left (r*A) 1]) hh'.le

end SingleControl.Signed
