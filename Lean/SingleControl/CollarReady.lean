module

public import SingleControl.CollarEdges
public import SingleControl.CollarFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Physical packet families at any interior regular height
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 1100000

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

variable {r₀ : ℝ} {o : Signed.OutsideData m q e a r₀}

variable {ξ H₁ : ℝ}

variable {ι : Type} {A₀ : ι → ℝ → ℝ} {μ₀ : ℝ → ℝ} {C₀ : Inlet.Fibre p t → Prop}


theorem Window.bounded (q : Window B U u) (e : Persistent dom B F U) :
    ∃ N, ∀ i, ∀ t ∈ q.levels, ‖(B.W i t,t)‖ ≤ N := by
  let := Classical.choice (finite_branches B)
  obtain ⟨N,hN⟩ := WavePacket.Word.weight_bound isCompact_Icc (q.inside.trans e.inside)
    (smooth_weight B (Subset.refl _))
  exact ⟨N,fun i t ht => hN i t (Ioo_subset_Icc_self ht)⟩

theorem Window.family (q : Window B U u) (e : Persistent dom B F U)
    (a : Aligned f c θ) (band : Band f Ω E δ R) (hY : ProfileLift p Y)
    (hp : ∀ k ∈ F, Probe.permitted p (Signed.traces dom p Y) k)
    (j : Inlet.Fibre p t) (hτ : 0 < τ) (ha : 2*τ < Real.pi) :
    ∃ (m : Cut.OutwardLift p Y) (L₀ L₁ l Q α : ℝ) (b₀ : ↥F → ℝ) (H₁ N : ℝ),
      u ∈ Ioo L₀ L₁ ∧ Family m q e a band j (Icc L₀ L₁) τ l Q α b₀ H₁ N := by
  let := Classical.choice (finite_branches B)
  obtain ⟨m,hcut,hc,k,hk⟩ := Signed.cleared_cut dom hY
  obtain ⟨r₀,hr₀,⟨o⟩⟩ := Signed.outside_data hk q e a band hp
  let g := q.m / 20
  have hg : 0 < g := by unfold g; linarith [q.positive]
  have hm : 10*g < q.m := by unfold g; linarith [q.positive]
  obtain ⟨l,hl,Q,hQ,hb⟩ := q.slopes (e := e)
  obtain ⟨D,hD,hprep⟩ := q.probe_budget e hg hr₀
  obtain ⟨N,hN⟩ := q.bounded e
  obtain ⟨α,b₀,r,M,ξ,L₀,L₁,hα,hb₀,h₀,h₁,hr,hw⟩ :=
    Edge.two_cuts (q.data e j) hN hg hm zero_lt_one (fun _ => D) (fun _ _ _ => hD)
      hτ ha hl hQ
  have hpr := hprep b₀ hr.bp hb₀
  have he := Window.uniform (τ := τ) o band hY hc hcut hp hr hpr hα.le hl hQ
    (fun i t ht => hb i t (Ioo_subset_Icc_self (hr.lev.inside ht)))
  obtain ⟨H₁,N',hf⟩ := he (by
    filter_upwards [hw] with T ht
    obtain ⟨ε,he,W,G,_,_,hW,hi,hj⟩ := ht.2.exists
    exact ⟨ht.1,ε,he.pos,W,G,hW,hi,hj⟩)
  exact ⟨m,L₀,L₁,l,Q,α,b₀,H₁,N',⟨h₀,h₁⟩,hf⟩

end SingleControl.CollarWave
