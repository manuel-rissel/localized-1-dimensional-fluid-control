module

public import SingleControl.CollarProjected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The calibrated rectangle estimate in physical wall coordinates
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

variable {S : Set Plane} {G₀ : Plane → Plane} {C₀ : Inlet.Fibre p t → Prop}

/-- Support and label conditions of the calibration windows.
The value μ may be frozen at the cell centre. -/
def Labels (f : Frame L) (θ : ℝ) (B : Inlet.Band p t) (K : Set ℝ)
    (C₀ : Inlet.Fibre p t → Prop) (τ T h : ℝ) {ι : Type}
    (g : ι → ℝ → ℝ) (μ : ℝ → ℝ) :=
  ∀ s j, g j s ≠ 0 → ∃ i, ∃ v ∈ K,
    f.point s = f.point (Aligned.branch θ B i v) ∧
    f.n s = f.n (Aligned.branch θ B i v) ∧
    (∃ k : ℤ, |v/h - k*(2*Real.pi)| ≤ τ) ∧
    (C₀ i → |μ s - 1 / (|deriv p.u (B.a i v)|)| ≤ T) ∧
    (¬ C₀ i → |μ s| ≤ T)

theorem Window.selection (q : Window B U u) (e : Persistent dom B F U)
    (a : Aligned f c θ) (band : Band f Ω E δ R)
    (hk : K ⊆ q.levels) (hc : IsCompact K) (hT : T ∈ Ioo (0:ℝ) 1)
    (hl : 0 < l) (hM : 0 ≤ M) (hN : ((M+1)/l+1) ≤ N)
    (hb : ∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q) (τ : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {S : Set Plane} {G : Plane → Plane}
      {C₀ : Inlet.Fibre p t → Prop} {ι : Type} {g : ι → ℝ → ℝ} {μ : ℝ → ℝ},
      Calibration.Moves (closure Ω) S G h N →
      SelectedRects B q.levels K C₀ R h T τ l Q M S G →
      Labels f θ B K C₀ τ T h g μ →
      (∀ s, |μ s| ≤ N) → (∀ s, |f.k s| ≤ N) →
      Calibration.Selection f (closure Ω) S G T h (T^6*h) N g μ := by
  have h₀ := q.sub.trans e.inside
  have hN' : 0 ≤ N := le_trans (by positivity) hN
  obtain ⟨z,P,hz,hP⟩ := anchors a band isOpen_Ioo h₀ hc hk N
  filter_upwards [hP,P.linear_depth band (show 0 ≤ N*2 by positivity) hT.1,
    eventually_small,Ioo_mem_nhdsGT (by linarith [band.positive] : 0 < R/8)]
      with h ha he hh hr
  intro S G C₀ ι g μ hm hrect hlabel hμ hcurv
  refine ⟨hm,hμ,hcurv,?_⟩
  intro s j hj A hA
  obtain ⟨i,v,hv,hpt,hn,hphase,h₁,h₂⟩ := hlabel s j hj
  obtain ⟨hd,hd',hbox⟩ := on_box hT hh.1 hA (hb i v hv) hphase
  obtain ⟨hs,hs'⟩ := hrect i _ hv _ hd hd' hbox
  refine le_trans (projected_at (e := e) band hz hk (ha i v hv _
    ⟨hd,hd'.trans hr.2.le⟩) hh.1 hT.1 hM hl (hb i v hv).1 hv hpt hn hs hs'
    (fun hx => by rw [dist_eq_norm]; exact hm.bound _ hx) ?_ h₁ h₂) ?_
  · intro hx
    have hi : f.point (Aligned.branch θ B i v) ∈ closure Ω := by
      have hv' := Ioo_subset_Icc_self (Aligned.interior B i (h₀ (hk hv)))
      rw [Aligned.branch,a.point _ hv']
      exact (c.frontier_mem dom (Or.inl hv')).1
    have hm' : G (site B i v (T^6*h*A)) ∈ closure Ω := interior_subset (hm.stays hx)
    rw [hpt,hn]
    apply he _ hi _ hm'
    rw [← a.site B i (h₀ (hk hv))] at hx ⊢
    refine (hm.distance hd.le hx).trans ?_
    rw [mul_assoc N 2]
    exact mul_le_mul_of_nonneg_left (show h + T^6*h*A ≤ 2*h by linarith) hN'
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hT.1.le) hh.1.le

end SingleControl.CollarWave
