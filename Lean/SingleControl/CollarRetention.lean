module

public import SingleControl.CollarSites
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Actual scaled phase and depth on the incident inverse branch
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

open Metric

def OnBranch (B : Inlet.Band p t) (U : Set ℝ) (i : Inlet.Fibre p t)
    (R h : ℝ) (x : Plane) (S : Set Plane) :=
  ∃ u ∈ U, ∃ d ∈ Ioo 0 (R/4), site B i u d = x ∧ position B i h u d ∈ S

theorem Band.unique_location (b : Band f Ω E δ R) (w : Wall L U)
    (h : ℝ) {s d t e : ℝ} (hd : |d| ≤ R) (he : |e| ≤ R)
    (hx : f.chart s d = f.chart t e) : w.location h s d = w.location h t e := by
  obtain ⟨hi,rfl⟩ := b.same_depth hd he hx
  have hr {q : ℝ → ℝ} (hp : Function.Periodic q L) (s : ℝ) :
      q (toIcoMod f.length 0 s) = q s := by
    have hz := hp.zsmul (toIcoDiv f.length 0 s) (toIcoMod f.length 0 s)
    rw [toIcoMod_add_toIcoDiv_zsmul] at hz
    exact hz.symm
  rw [Wall.location,Wall.location,← hr w.repeat_q s,← hr (periodic_deriv w.repeat_q) s,
    hi,hr w.repeat_q,hr (periodic_deriv w.repeat_q)]

theorem patch_location (a : Aligned f c θ) (b : Band f Ω E δ R) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (i : Inlet.Fibre p t) {x : Plane} {S : Set Plane}
    (hp : x ∈ patch B i U (R/4)) (hx : AtLevel (a.standard B ho hs) f R h x S) :
    OnBranch B U i R h x S := by
  obtain ⟨u,hu,d,hd,rfl⟩ := hp
  obtain ⟨y,_,e,he,heq,hm⟩ := hx
  have he' : |e| ≤ R := by rw [abs_of_pos he.1];linarith [he.2,b.positive]
  have hd' : |d| ≤ R := by linarith [b.positive]
  have hi := heq.trans (a.site B i (hs hu) d).symm
  have h₁ := (b.same_depth he' hd' hi).2
  refine ⟨u,hu,d,h₁ ▸ he,rfl,?_⟩
  rw [b.unique_location _ h he' hd' hi,a.location B ho hs i hu] at hm
  exact hm

def Retained (w : Wall L U) (f : Frame L) (B : Inlet.Band p t) (K : Set ℝ)
    (R h M : ℝ) :=
  ∀ i : Inlet.Fibre p t, ∀ u ∈ K, ∀ d ∈ Ioc 0 (R/8), ∀ x,
    dist x (site B i u d) ≤ M*h → ∀ S, AtLevel w f R h x S → OnBranch B U i R h x S

theorem retained_eventually (a : Aligned f c θ) (b : Band f Ω E δ R) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (hc : IsCompact K) (hk : K ⊆ U) (M : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Retained (a.standard B ho hs) f B K R h M := by
  let := Classical.choice (finite_branches B)
  apply eventually_all.mpr
  intro i
  obtain ⟨r,hr,hm⟩ := patch_margin a b ho hs hc hk i
  have ht : Tendsto (fun h => M*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul M
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with h he
  intro u hu d hd x hx S ht
  exact patch_location a b ho hs i (hm u hu d hd x (hx.trans_lt he)) ht

end SingleControl.CollarWave
