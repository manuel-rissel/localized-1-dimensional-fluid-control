module

public import SingleControl.CollarJumps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Localizing all physically surviving words near the same inlet branch
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word Real SingleControl.Cone.Rough

variable {L R δ h d : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {z : Scale L} {l : Leg U}
variable {x₀ x y : Plane} {P : Projection w z f R} {A : List (Action w f Ω)}
  {a : Leg U → Action w f Ω} {W : List (Leg U)} {D : Set Plane}
  {r K C M ε : ℝ}

open Planar.ArcControl
variable {c : Arcs Ω Γ} {p : Densities c} {t θ : ℝ} {B : Inlet.Band p t}

theorem Walk.short_from (hw : Walk r D A x y) (hr : |r| ≤ 1) (hK : 0 ≤ K) (hh : 0 < h)
    (he : ∀ a ∈ A, ∀ x ∈ D, ‖a.flow.Z x‖ ≤ K*h)
    (hx : dist x x₀ ≤ C*h) (hm : (A.length:ℝ)*K+C ≤ M) :
    Walk r {q | q ∈ D ∧ dist q x₀ ≤ M*h} A x y := by
  apply (hw.short hr hK hh he).mono
  rintro q ⟨hq,hd⟩
  refine ⟨hq,(dist_triangle _ x _).trans ((add_le_add hd hx).trans ?_)⟩
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right hm hh.le

theorem Ready.short (ha : Ready P h K a W) (hh : 0 < h) (hK : 0 ≤ K) (rev : Bool)
    (hD : D ⊆ closure Ω)
    (hw : Walk (orientation rev) D (physicalOrder rev (W.map a)) x y) (hx : dist x x₀ ≤ C*h) :
    Walk (orientation rev) {q | q ∈ D ∧ dist q x₀ ≤ ((W.length:ℝ)*K+C)*h}
      (physicalOrder rev (W.map a)) x y := by
  refine hw.short_from (by cases rev <;> simp [orientation]) hK hh ?_ hx
    (by cases rev <;> simp [physicalOrder])
  intro A hA x hx
  have hm : A ∈ W.map a := by cases rev <;> simpa [physicalOrder] using hA
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
  exact (ha _ hl).speed_closed (hD hx)

theorem patch_interior (a : Aligned f c θ) (b : Band f Ω E δ R) (hs : U ⊆ Ioo B.low B.high)
    (i : Inlet.Fibre p t) (hx : x ∈ closure Ω \ c.ξ '' Ioo 0 c.L)
    (hp : x ∈ patch B i U (R/4)) : x ∈ Ω := by
  obtain ⟨u,hu,d,hd,rfl⟩ := hp
  by_contra he
  have hw : site B i u d ∈ frontier Ω := ⟨hx.1,fun hi => he (interior_subset hi)⟩
  rw [b.wall] at hw
  obtain ⟨s,hs'⟩ := hw
  have h₁ : f.chart s 0 = f.chart (Aligned.branch θ B i u) d := by
    rw [f.at_wall,hs',a.site B i (hs hu)]
  have h₀ := (b.same_depth (by simpa using b.positive.le)
    (by linarith [b.positive]) h₁).2
  apply hx.2
  exact ⟨B.a i u,Aligned.interior B i (hs hu),by simp [site,inletPoint,← h₀]⟩

theorem eventually_interior (a : Aligned f c θ) (b : Band f Ω E δ R) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) {K : Set ℝ} (hc : IsCompact K) (hk : K ⊆ U) (M : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, ∀ u ∈ K, ∀ d ∈ Ioc 0 (R/8),
      ∀ x ∈ closure Ω \ c.ξ '' Ioo 0 c.L, dist x (site B i u d) ≤ M*h → x ∈ Ω := by
  let := Classical.choice (finite_branches B)
  apply eventually_all.mpr
  intro i
  obtain ⟨r,hr,hm⟩ := patch_margin a b ho hs hc hk i
  have ht : Tendsto (fun h => M*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul M
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with h he
  intro u hu d hd x hx hv
  exact patch_interior a b hs i hx (hm u hu d hd x (hv.trans_lt he))

end SingleControl.CollarWave
