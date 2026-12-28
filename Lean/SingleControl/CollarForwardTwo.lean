module

public import SingleControl.CollarForward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Exact classification of the incident rectangles by the physical survivor set
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 1200000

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

variable {w : Wall L q.levels} {A₁ A₂ : List (Action w f Ω)}

def delivery (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y) {w : Wall L U}
    (A₁ A₂ : List (Action w f Ω)) (α : ℝ) (b₀ : ↥F → ℝ) (T h : ℝ) :=
  Signed.transport dom m (T*h) A₂ (Signed.schedule F b₀ (T*h)) ∘
    (m.flow.Φ (α*T*h) ∘ Signed.forward_waves A₁)

def survivors (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y) {w : Wall L U}
    (A₁ A₂ : List (Action w f Ω)) (α : ℝ) (b₀ : ↥F → ℝ) (T h : ℝ) :=
  (Signed.forward_waves A₁ ⁻¹' Cut.initial m.flow Ω (α*T*h)) ∩
    (m.flow.Φ (α*T*h) ∘ Signed.forward_waves A₁) ⁻¹'
      Signed.survivors dom m (T*h) A₂ (Signed.schedule F b₀ (T*h))

def OnBox (c l Q T : ℝ) (z : Plane) :=
  ∃ y, PacketCut.Box c (l*T^7) (Q*T^5) y ∧ ∃ k, z = y + WavePacket.Word.turn k

theorem selected_at
    (hw : Realizes B K R h 0 M₁ (l*T^7/4/8) ε W A₁)
    (hf : CutTest dom m B q.levels K R h M₁ M₂ T α ε σ₁)
    (hp : ProbeTest dom B q.levels K (advance b₀) R h M₂ M₃ T ε σ₂)
    (hg : Realizes B K R h M₃ M₄ (T*g/4/8) ε G' A₂)
    (hc : CutTest dom m B q.levels K R h M₄ M₅ T 1 ε σ₃)
    (hmodel : (q.data e j).Two K α b₀ τ l Q g M T ε W G')
    (hk : K ⊆ q.levels) (hT : 0 < T) (hG : 0 < g)
    (hv : v ∈ K) (hd : d ∈ Ioc 0 (R/8)) (hd₁ : d ∈ Ioc 0 σ₁)
    (hd₂ : d ∈ Ioc 0 σ₂) (hd₃ : d ∈ Ioc 0 σ₃)
    (hbox : OnBox τ l Q T (position B i h v d)) :
    let x := site B i v d
    (x ∈ survivors dom m A₁ A₂ α b₀ T h ↔ (q.data e j).C i) ∧
    ((q.data e j).C i → OnBranch B q.levels i R h (delivery dom m A₁ A₂ α b₀ T h x)
      {p | |p.2-1| ≤ T*(M+g)}) := by
  obtain ⟨z,hz,k,hk'⟩ := hbox
  have h₀ := hmodel i v hv z hz k
  rw [← hk'] at h₀
  obtain ⟨h₁,p₁,hp₁,hout,hin⟩ := hw.forward hv hd (by simp) (OnBranch.site B i h (hk hv) hd) h₀
  have hcut := hf i v hv d hd₁ _ h₁ _ hp₁
  by_cases he : (q.data e j).W i
  · have hk₀ : 0 < T*g/2 := by positivity
    obtain ⟨h₂,hr⟩ := hcut.2.2 _ hk₀ _ (hin he)
    obtain ⟨p₂,hp₂,hcross⟩ := hr.point
    change PacketCut.Across (PacketCut.Probe (inputs dom B F) b₀ i v) _ _ _ _ _ at hcross
    rw [← vectors_advance] at hcross
    obtain ⟨_,h₃,hp₃⟩ := hp i v hv d hd₂ _ hcut.1 _ hp₂ _ hk₀ _ hcross
    rw [walk_advance] at h₃ hp₃
    obtain ⟨p₃,hp₃',hfinal⟩ := hp₃.point
    obtain ⟨h₄,h₅⟩ := finish_second hg hc hv hd hd₃ h₃ hp₃' hfinal
    exact ⟨⟨fun h => h₄.mp h.2,fun h => ⟨h₂,h₄.mpr h⟩⟩,h₅⟩
  exact ⟨⟨fun h => False.elim (hcut.2.1 (hout he)
    (fun _ ht => subset_closure (h.1 _ ht))),fun h => False.elim (he h.1)⟩,
    fun h => False.elim (he h.1)⟩

end SingleControl.CollarWave
