module
public import SingleControl.SignedEndClear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint neighborhood and scale for both backward words -/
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


/-- Choose all constants before the cut duration, probe weights, or
wave list. The same proof then applies to either cut. -/
structure OutsideData (m : Cut.OutwardLift p Y) (q : Window B U u)
    (e : Persistent dom B F U) (a : Aligned f c θ) (r : ℝ) where
  V : Set Plane
  N : Set Plane
  d : ℝ
  k : ℝ
  width : 0 < d
  thick : ∀ x ∈ N, ball x d ⊆ V
  middle : Trimmed m N r
  ends : EndClear m k
  bound : 4*r ≤ k
  wave : ∀ v : Action (q.wall e a) f Ω, ∀ x ∈ frontier Ω, x ∈ V → v.g.ψ x = 0
  probe : ∀ k ∈ F, ∀ x ∈ frontier Ω, x ∈ V → (stream dom p k).ψ x = 0

theorem outside_data {k : ℝ} (hc : EndClear m k)
    (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (b : CollarWave.Band f Ω E δ R) {Z : Set (ℝ → ℝ)}
    (hk : ∀ k ∈ F, Separate.Probe.permitted p Z k) :
    ∃ r > 0, Nonempty (OutsideData m q e a r) := by
  obtain ⟨V,hv,hs⟩ := all_wave_ends q e a b
  obtain ⟨D,hd,hp⟩ := all_probe_ends dom p F hk
  obtain ⟨N,hn,d,h₁,h₂⟩ := (hv.inter hd).uniform
  obtain ⟨s,hs'⟩ := trimmed dom m hn.op hn.first hn.last
  let r := min s (k/4)
  have hr : 0 < r := lt_min hs'.1 (div_pos hc.1 (by norm_num))
  refine ⟨r,hr,⟨V ∩ D,N,d,k,h₁,h₂,⟨hr,?_⟩,hc,?_,fun v x hx h => hs v x hx h.1,
    fun j hj x hx h => hp j hj x hx h.2⟩⟩
  · filter_upwards [hs'.2,eventually_small] with d hv hh
    intro x hx h y hy
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (by norm_num : (0:ℝ) ≤ 4)) hh.1.le).trans (hv x hx h y hy)
  · linarith [show r ≤ k/4 from min_le_right _ _]

theorem OutsideData.near (o : OutsideData m q e a r) (b : CollarWave.Band f Ω E δ R)
    (hA : 0 < A) {ρ : ℝ} (hρ : 0 < ρ) (hs : H₀ ⊆ q.levels) (hw : Covers W H₀) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ Cut.initial m.flow (closure Ω) (A*h), x ∉ inlet c →
      x ∈ o.N → ¬ Incident B H₀ ρ x →
      ∃ y, Walk (-1) (inlet c)ᶜ (W.map (q.run e a b h)).reverse x y ∧ dist y x ≤ h ∧
        ∀ (P : Coeff I), (∀ l ∈ P, l.1 ∈ F) → ∀ T > 0, CollarWave.travel dom p P * T ≤ r*A →
          CollarWave.traces dom p h (inlet c)ᶜ (times T P) y := by
  have hr := o.middle.1
  have hp : 0 < r*A := mul_pos hr hA
  have hf := off_wave q e a b hρ hs hw (lt_min hp zero_lt_one)
  filter_upwards [o.ends.barrier dom hA hr o.bound,hf,
    Ioo_mem_nhdsGT (div_pos o.width (show 0 < 3*(r*A) by positivity))] with h hb ht hh
  intro x hx hn hN hi
  let V := ball x (3*(r*A)*h)
  obtain ⟨D,hD,hc,hd⟩ := hb x hx hn
  have hv : V ⊆ o.V := (ball_subset_ball
    (by rw [mul_comm];exact ((lt_div_iff₀ (by positivity)).mp hh.2).le)).trans (o.thick x hN)
  have hh' := hh.1
  have hm : min (r*A) 1 * h ≤ r*A*h := mul_le_mul_of_nonneg_right (min_le_left _ _) hh'.le
  have hsub : ball x (min (r*A) 1 * h) ⊆ V := ball_subset_ball (by nlinarith)
  let Z := (W.map (q.run e a b h)).reverse
  have hw' : ∀ v ∈ Z, ∀ z ∈ frontier Ω, z ∈ V → v.g.ψ z = 0 :=
    fun v _ z hz hm => o.wave v z hz (hv hm)
  have h₀ := ht x (Cut.initial_sub m.flow (mul_pos hA hh').le hx) hn hi
    (fun v h z hz hm => hw' v h z hz (hsub hm))
  have h₁ := h₀.mono (inter_subset_right.trans hsub)
  have h₂ := walk_of_sweep (hD.waves dom b.regular hw' hd (sweep_of_walk h₁))
  have hy := (mem_ball.mp h₀.ends.2.2).le
  refine ⟨waves Z x,h₂.mono (compl_subset_compl.mpr hc),
    hy.trans (mul_le_of_le_one_left hh'.le (min_le_right _ _)),?_⟩
  intro P hP T hT ht'
  have hprobes : ∀ l ∈ times T P, ∀ z ∈ frontier Ω, z ∈ V → (stream dom p l.1).ψ z = 0 := by
    intro l hl z hz hm'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    exact o.probe j.1 (hP j hj) z hz (hv hm')
  refine traces_mono ?_ (compl_subset_compl.mpr hc)
  apply hD.probes dom b.regular hprobes h₂.ends.2
  apply traces_mono (traces_distance dom p (times T P) hh' _)
  intro z hz
  rw [Set.mem_ofPred_eq,travel_times dom p P hT] at hz
  apply mem_ball.mpr
  refine (dist_triangle _ (waves Z x) _).trans_lt ?_
  have he : dist (waves Z x) x ≤ r*A*h := hy.trans hm
  nlinarith [mul_le_mul_of_nonneg_right ht' hh'.le,mul_pos hp hh']

end SingleControl.Signed
