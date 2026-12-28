module

public import SingleControl.CollarCopies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Extending calibrated labels from one period to the entire wall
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

variable {ξ H₁ : ℝ}

variable {ι : Type} {A₀ : ι → ℝ → ℝ} {μ₀ : ℝ → ℝ} {C₀ : Inlet.Fibre p t → Prop}


variable {ψ φ : ℝ → ℝ}

variable [Fintype ι] {b₁ : ℝ → ℝ} {p₁ : Calibration.Preparation b₁}
  {v₁ : ι → ℝ} {r₁ R₁ A₂' B₁ : ℝ}

def periodicLabel (f : Frame L) (μ : ℝ → ℝ) (s : ℝ) :=
  μ (toIcoMod f.length 0 s)

theorem periodicLabel_eq (f : Frame L) (μ : ℝ → ℝ) (hs : s ∈ Ico 0 L) :
    periodicLabel f μ s = μ s := by
  rw [periodicLabel,representative_eq f hs]

def periodicTiles (f : Frame L) (z : Calibration.Tiles L h r₁ R₁ A₂' p₁ v₁ A₀ μ₀ ψ φ) :
    Calibration.Tiles L h r₁ R₁ A₂' p₁ v₁ A₀ (periodicLabel f μ₀) ψ φ where
  region := z.region
  center := z.center
  slope := z.slope
  window := z.window
  lo := z.lo
  hi := z.hi
  gain := z.gain
  width := z.width
  inner := z.inner
  measured := z.measured
  disjoint := z.disjoint
  small := z.small
  middle := z.middle
  bounded := z.bounded
  trace := z.trace
  off s hs hn := by rw [periodicLabel_eq f μ₀ hs];exact z.off s hs hn
  shape := z.shape
  size := z.size
  regular := z.regular
  controls := z.controls
  selected i s hs := by rw [periodicLabel_eq f μ₀ (z.inner i hs)];exact z.selected i s hs
  other := z.other
  calibrated := z.calibrated

theorem periodicLabel_bound (f : Frame L) (z : Calibration.Tiles L h r₁ R₁ A₂' p₁ v₁ A₀ μ₀ ψ φ)
    (hl : 0 < l) (hH : 1/l ≤ H₁)
    (hz : ∀ i, (z.region i).Nonempty → l ≤ z.slope i) (s : ℝ) :
    |periodicLabel f μ₀ s| ≤ H₁ := by
  let y := toIcoMod f.length 0 s
  change |μ₀ y| ≤ H₁
  by_cases hs : ∃ i, y ∈ z.region i
  · obtain ⟨i,hi⟩ := hs
    have he := hz i ⟨y,hi⟩
    rw [z.selected i y hi,abs_of_pos (one_div_pos.mpr (hl.trans_le he))]
    exact (one_div_le_one_div_of_le hl he).trans hH
  rw [(z.off _ (representative_mem f s) (not_exists.mp hs)).2,abs_zero]
  exact (one_div_pos.mpr hl).le.trans hH

omit [Fintype ι] in
theorem periodic_cells (a : Aligned f c θ) (hk : K ⊆ Ioo B.low B.high)
    (hp : ∀ i, Function.Periodic (A₀ i) L)
    (hw : ∀ s ∈ Ico (0:ℝ) L, ∀ j, A₀ j s ≠ 0 →
      ∃ i, ∃ v ∈ K, ∃ k : ℤ, (k:ℝ)*(2*Real.pi)*h ∈ K ∧
        |v - k*(2*Real.pi)*h| ≤ τ*h ∧ Aligned.branch θ B i v = s ∧
        (C₀ i → μ₀ s = 1 / |deriv (fullTrace f θ p.u)
          (Aligned.branch θ B i (k*(2*Real.pi)*h))|) ∧ (¬ C₀ i → μ₀ s = 0)) :
    CellLabels f θ B K C₀ τ h A₀ (periodicLabel f μ₀) := by
  intro s j hj
  have he : A₀ j (toIcoMod f.length 0 s) ≠ 0 := by rw [representative (hp j) f s];exact hj
  obtain ⟨i,v,hv,k,hk',hx,hi,hn,ho⟩ := hw _ (representative_mem f s) j he
  refine ⟨i,v,hv,k,hk',hx,?_,fun h' => ?_,ho⟩
  · rw [← label_rep f θ s,← hi]
    exact branch_label a (hk hv) _
  simpa only [periodicLabel,branch_slope a (hk hk')] using hn h'

end SingleControl.CollarWave
