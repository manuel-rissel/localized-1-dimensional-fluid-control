module

public import SingleControl.CollarBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Simultaneous backward clearance for the two cuts chosen in the model
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 1000000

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

variable {ξ : ℝ}

theorem empty_probes (dom : Domain Ω Γ) (B : Inlet.Band p t) (K : Set ℝ)
    (hκ : 0 < κ) (T : ℝ) : SmallProbes dom B K ([] : Coeff I) κ T := by
  intro i v hv z hz
  have he := hz.bound
  simp [vectors] at he
  simp [he]; positivity

theorem Window.two_clear (o : Signed.OutsideData m q e a r₀)
    (band : Band f Ω E δ R) (hY : ProfileLift p Y) (hc : Cut.Clears m)
    (hN : 0 < N) (hn : q.MetricBound R N)
    (hr : (q.data e j).Ready K α b₀ g r M ξ) (hpr : Affordable dom B q.levels b₀ g r₀)
    (hs : PacketCut.Scale τ l Q α q.m g r M T) (hl : 0 < l) (he : 0 < ε)
    (hw : InverseTest B q.levels (l*T^7/4) ε W)
    (hv : InverseTest B q.levels (T*g/4) ε G') :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∀ x ∈ Cut.initial m.flow (closure Ω) (α*T*h),
        Clear dom p (W.map (q.run e a band h)) ([] : Coeff I) h T (1+23*N) x) ∧
      (∀ x ∈ Cut.initial m.flow (closure Ω) (T*h),
        Clear dom p (G'.map (q.run e a band h)) (retreat b₀) h T (1+23*N) x) := by
  have ht := hs.pos
  have hg := hr.dp
  have hα := hr.ap
  have hm : 10*g < q.m := hr.dm
  have hκ : l*T^7/4 ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,by linarith [hs.clear,mul_lt_mul_of_pos_left hr.rp.2 ht,hs.low]⟩
  have hf : l*T^7/4 < α*T*q.m := by
    linarith [hs.thin,hs.cut,show 0 < l*T^7 by positivity]
  have hκ' : T*g/4 ∈ Ioo (0:ℝ) 1 := ⟨by positivity,by linarith [hs.low]⟩
  have hv' : T*g/4 < 1*T*q.m := by
    linarith [mul_lt_mul_of_pos_left hm ht,mul_pos ht hg]
  have h₁ := Window.clear o band hY hc hα ht hκ hf he hN hn W hw ([] : Coeff I)
    (by simp) (empty_probes dom B _ hκ.1 T) (by
      simp only [travel,List.map_nil,List.sum_nil,zero_mul]
      exact (mul_pos o.middle.1 (mul_pos hα ht)).le)
  have h₂ := Window.clear o band hY hc zero_lt_one ht hκ' hv' he hN hn G' hv (retreat b₀)
    (by
      intro z hz
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hz
      exact k.property)
    (hpr.2.2 T ht) (by rw [one_mul]; exact mul_le_mul_of_nonneg_right hpr.2.1 ht.le)
  rw [one_mul] at h₂
  exact h₁.and h₂

end SingleControl.CollarWave
