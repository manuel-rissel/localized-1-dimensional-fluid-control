module

public import SingleControl.CollarForwardTwo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Uniform physical selection and scaled height on all prescribed rectangles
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

def SelectedRects (B : Inlet.Band p t) (U K : Set ℝ) (C : Inlet.Fibre p t → Prop)
    (R h T τ l Q M : ℝ) (S : Set Plane) (G : Plane → Plane) :=
  ∀ i, ∀ v ∈ K, ∀ d > 0, d ≤ h → OnBox τ l Q T (position B i h v d) →
    (site B i v d ∈ S ↔ C i) ∧
    (C i → OnBranch B U i R h (G (site B i v d)) {p | |p.2-1| ≤ T*M})

theorem Window.selected_rects (q : Window B U u) (e : Persistent dom B F U)
    (a : Aligned f c θ) (band : Band f Ω E δ R) (m : Cut.OutwardLift p Y)
    (hk : K ⊆ q.levels) (hc : IsCompact K) (hY : ProfileLift p Y)
    (hα : 0 < α) (hT : 0 < T) (hg : 0 < g) (hl : 0 < l) (he : 0 < ε)
    {W G : List (Leg q.levels)}
    (hmodel : (q.data e j).Two K α b₀ τ l Q g M T ε W G) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      let A₁ := W.map (q.run e a band h)
      let A₂ := G.map (q.run e a band h)
      SelectedRects B q.levels K (q.data e j).C R h T τ l Q (M+g)
        (survivors dom m A₁ A₂ α b₀ T h) (delivery dom m A₁ A₂ α b₀ T h) := by
  have h₀ := q.sub.trans e.inside
  obtain ⟨M₁,h₁,hw⟩ := q.realizes e a band hk hc W le_rfl
    (by positivity : 0 < l*T^7/4/8) he
  obtain ⟨M₂,h₂,σ₁,hσ₁,hf⟩ := cut_test a band isOpen_Ioo h₀ hc hk dom hY m hT hα he M₁
  obtain ⟨M₃,h₃,σ₂,hσ₂,hp⟩ := probe_test a band isOpen_Ioo h₀ hc hk dom (advance b₀) T he M₂
  obtain ⟨M₄,_,hv⟩ := q.realizes e a band hk hc G (h₁.trans (h₂.trans h₃))
    (by positivity : 0 < T*g/4/8) he
  obtain ⟨_,_,σ₃,hσ₃,hc'⟩ := cut_test a band isOpen_Ioo h₀ hc hk dom hY m hT zero_lt_one he M₄
  filter_upwards [hw,hf,hp,hv,hc',Ioo_mem_nhdsGT hσ₁,Ioo_mem_nhdsGT hσ₂,
    Ioo_mem_nhdsGT hσ₃,Ioo_mem_nhdsGT (by linarith [band.positive] : 0 < R/8)]
      with h hw' hf' hp' hv' hc'' ht₁ ht₂ ht₃ ht
  dsimp only
  intro i v hv d hd hd' hbox
  exact selected_at hw' hf' hp' hv' hc'' hmodel hk hT hg hv ⟨hd,hd'.trans ht.2.le⟩
    ⟨hd,hd'.trans ht₁.2.le⟩ ⟨hd,hd'.trans ht₂.2.le⟩ ⟨hd,hd'.trans ht₃.2.le⟩ hbox

theorem on_box {A : ℝ} (hT : T ∈ Ioo (0:ℝ) 1) (hh : 0 < h)
    (hA : A ∈ Icc T (1/T)) (hs : |deriv p.u (B.a i v)| ∈ Icc l Q)
    (hphase : ∃ k : ℤ, |v/h - k*(2*Real.pi)| ≤ τ) :
    let d := T^6*h*A
    0 < d ∧ d ≤ h ∧ OnBox τ l Q T (position B i h v d) := by
  obtain ⟨k,hk⟩ := hphase
  have hp : 0 < T := hT.1
  have he : 0 < A := hp.trans_le hA.1
  have h₁ : T^6*A ≤ T^5 :=
    (mul_le_mul_of_nonneg_left hA.2 (by positivity : 0 ≤ T^6)).trans_eq (by field_simp)
  refine ⟨by positivity,?_,(v/h - k*(2*Real.pi),|deriv p.u (B.a i v)| * (T^6*A)),⟨hk,?_,?_⟩,k,?_⟩
  · rw [mul_right_comm]
    exact mul_le_of_le_one_left hh.le (h₁.trans (pow_le_one₀ hp.le hT.2.le))
  · rw [pow_succ]
    exact mul_le_mul hs.1 (mul_le_mul_of_nonneg_left hA.1 (by positivity))
      (by positivity) (abs_nonneg _)
  · exact mul_le_mul hs.2 h₁ (by positivity) ((abs_nonneg _).trans hs.2)
  · ext <;> simp [position,WavePacket.Word.turn]
    field_simp

end SingleControl.CollarWave
