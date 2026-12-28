module

public import SingleControl.CollarTransport
public import SingleControl.SignedOutside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Global clearance and physical displacement of the reversed lists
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

variable {r₀ : ℝ} {o : Signed.OutsideData m q e a r₀}

theorem Window.clear (o : Signed.OutsideData m q e a r₀)
    (band : Band f Ω E δ R) (hY : ProfileLift p Y) (hc : Cut.Clears m)
    (hr : 0 < r) (hT : 0 < T) (hκ : κ ∈ Ioo (0:ℝ) 1) (hcut : κ < r*T*q.m)
    (hε : 0 < ε) (hM : 0 < M) (hm : q.MetricBound R M)
    (W : List (Leg q.levels)) (hw : InverseTest B q.levels κ ε W)
    (b : Coeff I) (hb : ∀ l ∈ b, l.1 ∈ F) (hp : SmallProbes dom B q.levels b κ T)
    (ht : travel dom p b * T ≤ r₀*(r*T)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ Cut.initial m.flow (closure Ω) (r*T*h),
      Clear dom p (W.map (q.run e a band h)) b h T (1+23*M) x := by
  obtain ⟨K,hK,_,hk,hW⟩ := Signed.enlarge isOpen_Ioo isCompact_empty (empty_subset _) W
  obtain ⟨ρ,hρ,hi⟩ := q.central e a band m hk hK hY hr hT hκ hcut hε hM hm W
    (fun i v hv => hw i v (hk hv)) b (fun i v hv => hp i v (hk hv))
  filter_upwards [hi,Signed.outside_list o band hc (mul_pos hr hT) hρ hk hW b hb hT ht,
    eventually_small] with h hin hout hh
  intro x hx
  by_cases he : Signed.Incident B K ρ x
  · obtain ⟨i,v,d,hv,hd,rfl⟩ := he
    obtain ⟨y,hy,h₁,h₂⟩ := hin i _ hv _ hd hx
    exact ⟨y,hy,h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hh.1.le),h₂⟩
  obtain ⟨y,hy,h₁,h₂⟩ := hout x hx he
  exact ⟨y,hy,h₁.trans (le_mul_of_one_le_left hh.1.le (by linarith)),h₂⟩

theorem Clear.back (he : Clear dom p A₁ b h T M x) :
    dist (Signed.waves A₁.reverse x) x ≤ M*h ∧
    traces dom p h (Reversal.inlet c)ᶜ (times T b) (Signed.waves A₁.reverse x) := by
  obtain ⟨y,hy,hd,ht⟩ := he
  have h : Signed.waves A₁.reverse x = y := hy.finish
  rw [h]
  exact ⟨hd,ht⟩

theorem Clear.wave (he : Clear dom p A₁ b h T M x) :
    ∃ y, Walk (-1) (Reversal.inlet c)ᶜ A₁.reverse x y :=
  he.imp (fun _ h => h.1)

theorem clear_schedule (hb : ∀ k, 0 < b₀ k) (hh : 0 < h) (ht : 0 < T)
    (he : ∀ x ∈ D, Clear dom p A₁ (retreat b₀) h T M x) :
    Signed.path_clear dom p (Signed.waves A₁.reverse '' D) (Signed.schedule F b₀ (T*h)) := by
  apply schedule_clear hb hh ht
  rintro _ ⟨x,hx,rfl⟩
  exact (he _ hx).back.2

end SingleControl.CollarWave
