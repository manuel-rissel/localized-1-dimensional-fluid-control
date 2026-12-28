module

public import SingleControl.CollarInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A displacement bound uniform in the chosen finite word
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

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

namespace Window
variable (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
  (band : Band f Ω E δ R)

def MetricBound (q : Window B U u) (R M : ℝ) : Prop :=
  ∀ i, ∀ v ∈ q.levels, ∀ d ∈ Ioo 0 (R/4), ∀ y ∈ q.levels, ∀ d' ∈ Ioo 0 (R/4),
    ∀ h > 0, dist (site B i v d) (site B i y d') ≤
      M*(h*dist (position B i h v d) (position B i h y d'))

include e a in
theorem metric (R : ℝ) (hr : 0 < R) : ∃ M > 0, q.MetricBound R M := by
  let := Classical.choice (finite_branches B)
  obtain ⟨_,_,C,hC,hs⟩ := q.slopes (e := e)
  let S := Icc q.left q.right ×ˢ Icc 0 (C*R)
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hv : Convex ℝ S := (convex_Icc _ _).prod (convex_Icc _ _)
  have ht (i : Inlet.Fibre p t) :=
    (inverse_smooth (q.inside.trans e.inside) i f θ S (fun _ h => h.1)).exists_lipschitzOnWith
      (by simp) hv hc
  choose N hN using ht
  obtain ⟨M,hM⟩ := (Set.finite_range (fun i => (N i : ℝ))).bddAbove
  have hm (i) : (N i : ℝ) ≤ |M|+1 := (hM (Set.mem_range_self i)).trans
    ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨|M|+1,by positivity,?_⟩
  intro i v hv d hd y hy d' hd' h hh
  have hi (t e) (ht : t ∈ q.levels) (he : e ∈ Ioo 0 (R/4)) :
      h • position B i h t e ∈ S := by
    simp only [position,Prod.smul_mk,smul_eq_mul,mul_div_cancel₀ _ hh.ne']
    exact ⟨Ioo_subset_Icc_self ht,mul_nonneg (abs_nonneg _) he.1.le,
      mul_le_mul (hs i t (Ioo_subset_Icc_self ht)).2 (by linarith [he.2]) he.1.le hC.le⟩
  have h' := (hN i).dist_le_mul _ (hi v d hv hd) _ (hi y d' hy hd')
  rw [inverse_position a (e.inside (q.sub hv)) hh,inverse_position a (e.inside (q.sub hy)) hh,
    dist_eq_norm (h • _),← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hh,← dist_eq_norm] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right (hm i) (mul_nonneg hh.le dist_nonneg))

theorem MetricBound.close {q : Window B U u} (hm : q.MetricBound R M) (hM : 0 < M)
    (hh : 0 < h) (hv : v ∈ q.levels) (hd : d ∈ Ioc 0 (R/8))
    (hy : OnBranch B q.levels i R h y {z | κ < z.2 ∧ dist z (position B i h v d) ≤ 23}) :
    dist y (site B i v d) ≤ (23*M)*h := by
  obtain ⟨w,hw,d',hd',rfl,_,hdist⟩ := hy
  have he := hm i w hw d' hd' v hv d ⟨hd.1,by linarith [hd.1,hd.2]⟩ _ hh
  exact he.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hdist hh.le) hM.le).trans_eq (by ring))

end Window
end SingleControl.CollarWave
