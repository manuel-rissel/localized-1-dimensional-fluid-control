module

public import SingleControl.CollarRobust
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Simultaneous physical realizations on the selected cut band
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
variable {dom : Domain Ω Γ} {I : Set ℝ} {F : Finset (Separate.Probe I)}
  {C M κ ε : ℝ}

namespace Window
variable (q : Window B U u) (e : Persistent dom B F U) (j : Inlet.Fibre p t)
  (a : Aligned f c θ) (b : Band f Ω E δ R)

def wall (e : Persistent dom B F U) (a : Aligned f c θ) : Wall L q.levels :=
  a.standard B isOpen_Ioo (q.sub.trans e.inside)

def run (e : Persistent dom B F U) (a : Aligned f c θ) (b : Band f Ω E δ R)
    (h : ℝ) (l : Leg q.levels) : Action (q.wall e a) f Ω := (q.wall e a).program b dom h l

theorem realizes (hk : K ⊆ q.levels) (hc : IsCompact K) (W : List (Leg q.levels))
    (hC : 0 ≤ C) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ M : ℝ, C ≤ M ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      Realizes B K R h C M κ ε W (W.map (q.run e a b h)) :=
  realize_robust a b dom isOpen_Ioo (q.sub.trans e.inside) hc hk W hC hκ hε

theorem clear_patch (l : Leg q.levels) {r : ℝ} {x : Plane}
    (hx : ∀ i, ∀ v ∈ tsupport l.a.toFun, r ≤ dist x (c.ξ (B.a i v))) :
    ClearPatch (q.wall e a) f l r x := by
  intro s hs
  obtain ⟨i,_,he,_,_⟩ := a.cover B isOpen_Ioo (q.sub.trans e.inside) (l.a.inside hs)
  rw [he]
  exact hx _ _ hs

theorem off_patch (l : Leg q.levels) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ closure Ω, ∀ r ∈ Ioc (0:ℝ) 1,
      (∀ i, ∀ v ∈ tsupport l.a.toFun, r ≤ dist x (c.ξ (B.a i v))) →
      ‖(q.run e a b h l).flow.Z x‖ ≤ M*h^2/r := by
  obtain ⟨M,hM,hm⟩ := (q.wall e a).off_patch_closure b dom l
  refine ⟨M,hM,?_⟩
  filter_upwards [hm] with h he
  exact fun _ hx _ hr hv => he _ hx _ hr (q.clear_patch e a l hv)

theorem on_site (i : Inlet.Fibre p t) {v : ℝ} (hv : v ∈ q.levels) :
    f.chart (Aligned.branch θ B i v) d = site B i v d ∧
    (q.wall e a).frozen (Aligned.branch θ B i v) = ((q.data e j).w i v,v) ∧
    (q.wall e a).location h (Aligned.branch θ B i v) d = position B i h v d := by
  have hs := q.sub.trans e.inside
  exact ⟨a.site B i (hs hv) d,Prod.ext (a.weight B isOpen_Ioo hs i hv)
    (a.speed B isOpen_Ioo hs i hv),a.location B isOpen_Ioo hs i hv _ _⟩

end Window
end SingleControl.CollarWave
