module

public import SingleControl.CollarCentral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Forward execution of robust wave and cut tests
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

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

theorem OnBranch.point (h' : OnBranch B U i R h x {q | J q}) :
    ∃ y, OnBranch B U i R h x {y} ∧ J y := by
  obtain ⟨v,hv,d,hd,hx,he⟩ := h'
  exact ⟨_,⟨v,hv,d,hd,hx,rfl⟩,he⟩

theorem Realizes.forward {W : List (Leg U)}
    (ha : Realizes B K R h C M κ ε W A₁) (hv : v ∈ K) (hd : d ∈ Ioc 0 (R/8))
    (hx : dist x (site B i v d) ≤ C*h) (h₀ : OnBranch B U i R h x {y})
    (hr : PacketCut.Robust (B.W i v,v) W y κ ε J) :
    dist (Signed.forward_waves A₁ x) (site B i v d) ≤ M*h ∧
    ∃ z, OnBranch B U i R h (Signed.forward_waves A₁ x) {z} ∧ J z := by
  obtain ⟨z,hw,hz⟩ := ha i _ hv _ hd x hx y h₀ false J hr
  have he : Signed.forward_waves A₁ x = z := hw.finish
  rw [he]
  exact ⟨hw.ends.2.2.1,hz.point⟩

theorem CutTest.at_one (hc : CutTest dom m B U K R h C M T 1 ε σ)
    (hv : v ∈ K) (hd : d ∈ Ioc 0 σ) (hx : dist x (site B i v d) ≤ C*h)
    (hy : OnBranch B U i R h x {y}) :
    (PacketCut.Lost (B.Xtest i (Separate.Y dom p) v) y T ε →
      x ∉ Cut.initial m.flow Ω (T*h)) ∧
    ∀ κ > 0, ∀ J, PacketCut.Cut (B.Xtest i (Separate.Y dom p) v) y T κ ε J →
      x ∈ Cut.initial m.flow Ω (T*h) ∧
      OnBranch B U i R h (m.flow.Φ (T*h) x) {z | J z} := by
  have h₀ := hc i _ hv _ hd x hx y hy
  simp only [one_smul,one_mul] at h₀
  exact ⟨fun hl hh => h₀.2.1 hl (fun _ ht => subset_closure (hh _ ht)),h₀.2.2⟩

theorem finish_second {w : Wall L q.levels} {A : List (Action w f Ω)}
    (hg : Realizes B K R h M₃ M₄ (T*g/4/8) ε G' A)
    (hc : CutTest dom m B q.levels K R h M₄ M₅ T 1 ε σ)
    (hv : v ∈ K) (hd : d ∈ Ioc 0 (R/8)) (hd' : d ∈ Ioc 0 σ)
    (hx : dist x (site B i v d) ≤ M₃*h) (hy : OnBranch B q.levels i R h x {y})
    (hr : PacketCut.Robust (B.W i v,v) G' y (T*g/4/8) ε ((q.data e j).Final T g M ε i v)) :
    let z := Signed.forward_waves A x
    (z ∈ Cut.initial m.flow Ω (T*h) ↔ (q.data e j).C i) ∧
    ((q.data e j).C i → OnBranch B q.levels i R h (m.flow.Φ (T*h) z)
      {p | |p.2-1| ≤ T*(M+g)}) := by
  obtain ⟨hm,z,hz,hs,hl⟩ := hg.forward hv hd hx hy hr
  obtain ⟨hn,hc'⟩ := hc.at_one hv hd' hm hz
  have hlive (h : (q.data e j).C i) := hc' _ (by norm_num : (0:ℝ) < 1/2) _ (hs h)
  exact ⟨⟨fun h => Classical.byContradiction fun h' => hn (hl h') h,fun h => (hlive h).1⟩,
    fun h => (hlive h).2⟩

end SingleControl.CollarWave
