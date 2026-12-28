module

public import SingleControl.CollarBranchMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A single coordinate comparison for every starting point near the anchor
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

variable {i : Inlet.Fibre p t} {x : Plane} {S : Set Plane} {M : ℝ} {z : Scale L}

theorem OnBranch.region (e : OnBranch B U i R h x S) (a : Aligned f c θ)
    (b : Band f Ω E δ R) (hs : U ⊆ Ioo B.low B.high) :
    x ∈ Ω ∩ shell f (R/4) := by
  obtain ⟨u,hu,d,hd,rfl,_⟩ := e
  rw [← a.site B i (hs hu)]
  have he : |d| < R/4 := by rw [abs_of_pos hd.1]; exact hd.2
  exact ⟨(b.side _ _ (by linarith [b.positive])).mpr hd.1,
    ⟨(_,d),⟨mem_univ _,abs_lt.mp he⟩,rfl⟩⟩

theorem exact_branch (a : Aligned f c θ) (b : Band f Ω E δ R) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (hk : K ⊆ U) (P : Projection (a.standard B ho hs) z f R)
    (he : Exact P Ω K h M) (hr : Retained (a.standard B ho hs) f B K R h M)
    (hu : u ∈ K) (hd : d ∈ Ioc 0 (R/8)) (hx : x ∈ Ω ∩ shell f (R/4))
    (hm : dist x (site B i u d) ≤ M*h) :
    OnBranch B U i R h x S ↔ P.scaled h x ∈ S := by
  have h₀ := a.speed B ho hs i (hk hu)
  have h₁ := he (Aligned.branch θ B i u) (h₀.symm ▸ hu) d hd x hx
  rw [a.site B i (hs (hk hu))] at h₁
  refine ⟨fun h' => ?_,fun h' => hr i u hu d hd x hm _ (h₁ hm _ h')⟩
  obtain ⟨s,_,e,he,hsite,hq⟩ := h₁ hm {P.scaled h x} rfl
  obtain ⟨v,hv,e',he',hx',hpos⟩ := h'
  have ht : |e| ≤ R := by rw [abs_of_pos he.1]; linarith [he.2,b.positive]
  have ht' : |e'| ≤ R := by rw [abs_of_pos he'.1]; linarith [he'.2,b.positive]
  have eq := hsite.trans (hx'.symm.trans (a.site B i (hs hv) e').symm)
  have hg : P.scaled h x = _ := (show _ = P.scaled h x from hq).symm.trans
    (b.unique_location _ h ht ht' eq)
  rw [hg,a.location B ho hs i hv]
  exact hpos

end SingleControl.CollarWave
