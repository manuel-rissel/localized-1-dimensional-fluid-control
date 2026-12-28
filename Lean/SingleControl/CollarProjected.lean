module

public import SingleControl.CollarDepth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The projected physical height on each selected and discarded rectangle
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 900000

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Set ℝ} {F : Finset (Separate.Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {q : Window B U u} {e : Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

theorem height_arithmetic {D Y Z X μ : ℝ} (hl : 0 < l) (hd : l ≤ D) (hh : 0 < h)
    (hT : 0 < T) (_hM : 0 ≤ M) (hy : |Y-X*D| ≤ T*h) (hz : Y = h*Z)
    (hx : |Z-1| ≤ T*M) (he : |μ-1/D| ≤ T) :
    |X-h*μ| ≤ ((M+1)/l+1)*T*h := by
  have hD := hl.trans_le hd
  have hi : |X-h*(1/D)| ≤ (M+1)/l*T*h := by
    have ha : |X-h*(1/D)| * l ≤ |X*D-h| := by
      refine (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans_eq ?_
      rw [← abs_of_pos hD,← abs_mul,abs_of_pos hD]
      congr 1
      field_simp
    have hb : |X*D-h| ≤ T*h+h*(T*M) := by
      refine (abs_sub_le _ Y _).trans (add_le_add ?_ ?_)
      · rwa [abs_sub_comm]
      rw [hz,← mul_sub_one,abs_mul,abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left hx hh.le
    refine (mul_le_mul_iff_left₀ hl).mp ((ha.trans hb).trans_eq ?_)
    field_simp
    ring
  refine (abs_sub_le _ (h*(1/D)) _).trans
    ((add_le_add hi ?_).trans_eq (show (M+1)/l*T*h+h*T = _ by ring))
  rw [← mul_sub,abs_mul,abs_of_pos hh,abs_sub_comm]
  exact mul_le_mul_of_nonneg_left he hh.le

theorem projected_at {S : Set Plane} {G : Plane → Plane} {C₀ : Inlet.Fibre p t → Prop}
    {P : Projection (a.standard B isOpen_Ioo (q.sub.trans e.inside)) z f R}
    (band : Band f Ω E δ R) (hz : (a.standard B isOpen_Ioo
      (q.sub.trans e.inside)).Matches z K) (hk : K ⊆ q.levels)
    (ha : Anchor P i v d h N) (hh : 0 < h) (hT : 0 < T)
    (hM : 0 ≤ M) (hl : 0 < l) (hd : l ≤ |deriv p.u (B.a i v)|)
    (hv : v ∈ K) (hpt : f.point s = f.point (Aligned.branch θ B i v))
    (hn : f.n s = f.n (Aligned.branch θ B i v))
    (hs : site B i v d ∈ S ↔ C₀ i)
    (hs' : C₀ i → OnBranch B q.levels i R h (G (site B i v d)) {p | |p.2-1| ≤ T*M})
    (hg : site B i v d ∈ S → dist (G (site B i v d)) (site B i v d) ≤ N*h)
    (hy : site B i v d ∈ S → |P.depth (G (site B i v d)) -
      (-dot (G (site B i v d)-f.point s) (f.n s))*z.ρ (Aligned.branch θ B i v)| ≤ T*h)
    (he : C₀ i → |μ-1/(|deriv p.u (B.a i v)|)| ≤ T)
    (he' : ¬ C₀ i → |μ| ≤ T) :
    |Calibration.projected f S G s d - h*μ| ≤ ((M+1)/l+1)*T*h := by
  have hd₀ := q.sub.trans e.inside
  have hx : f.chart s d = site B i v d := by
    rw [Frame.chart,hpt,hn,← Frame.chart,a.site B i (hd₀ (hk hv))]
  rw [Calibration.projected,Calibration.pull,hx]
  by_cases hi : C₀ i
  · have hx' := hs.mpr hi
    rw [Set.indicator_of_mem hx',Function.comp_apply]
    have h₀ := hy hx'
    have hp := a.speed B isOpen_Ioo hd₀ i (hk hv)
    rw [hz _ (hp.symm ▸ hv),a.derivative B isOpen_Ioo hd₀ i (hk hv)] at h₀
    have hy' := hs' hi
    have hl' := (ha.chart _ (hy'.region a band hd₀).1 (hg hx') _).mp hy'
    exact height_arithmetic hl hd hh hT hM h₀ (P.scaled_depth hh _) hl' (he hi)
  rw [Set.indicator_of_notMem (mt hs.mp hi),zero_sub,abs_neg,abs_mul,abs_of_pos hh]
  refine (mul_le_mul_of_nonneg_left (he' hi) hh.le).trans ?_
  rw [mul_comm h T,mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity))

end SingleControl.CollarWave
