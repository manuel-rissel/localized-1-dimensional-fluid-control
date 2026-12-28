module

public import SingleControl.CollarBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Grid cardinality and the two-sided arclength estimates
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

variable {b₁ : ℝ → ℝ} {p₁ : Calibration.Preparation b₁}
  {r₁ R₁ gain B₁ B₂ O : ℝ} {V : Plane → Plane}

open Signed MeasureTheory
variable {χ : ℝ → ℝ} {k : ℤ} {K₀ : Set ℝ}

theorem cell_count (hc : IsCompact K) (G : LevelGrid K₀ K h) :
    (G.cells.card:ℝ)*h ≤ volume.real K / (2*Real.pi) := by
  have hd : (G.cells : Set ℤ).PairwiseDisjoint (meshCell h) := by
    intro i _ j _ h
    exact disjoint_left.mpr (fun x hi hj => h (((cell_iff G.pos).mp hi).symm.trans
      ((cell_iff G.pos).mp hj)))
  have he : ⋃ k ∈ G.cells, meshCell h k ⊆ K :=
    iUnion₂_subset fun k hk => G.keep _ hk
  have hm := measureReal_mono (μ := volume) he hc.measure_lt_top.ne
  have hl (k : ℤ) : volume.real (meshCell h k) = 2*Real.pi*h := by
    rw [meshCell,Real.volume_real_Ico_of_le (by linarith [mul_pos Real.pi_pos G.pos])]
    ring
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ico)
    (fun _ _ => (measure_mono Ico_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top |>.ne)] at hm
  simp only [hl,Finset.sum_const,nsmul_eq_mul] at hm
  exact (le_div_iff₀ (by positivity : 0 < 2*Real.pi)).mpr ((le_of_eq (by ring)).trans hm)

theorem cell_length (a : Aligned f c θ) (hθ : 0 < θ) (hL : θ + c.L < L)
    (hh : 0 < h) (ht : 0 < τ) (ha : τ < Real.pi) (hχ : ShapeJet χ τ M)
    (hN : 0 < N) (hj : Jet (fullTrace f θ p.u) 1 N) (hl : 0 < l)
    (hk : meshCell h k ⊆ Ioo B.low B.high) (i : Inlet.Fibre p t)
    (hp : ∀ v ∈ meshCell h k, l ≤ |deriv p.u (B.a i v)|) :
    volume.real (cellRegion θ B h i k) ∈ Icc ((τ/2/N)*h) (2*(Real.pi/l)*h) := by
  have hm : volume (cellRegion θ B h i k) < ⊤ :=
    (measure_mono ((region_inside hθ hL hk i).trans Ico_subset_Icc_self)).trans_lt
      isCompact_Icc.measure_lt_top
  constructor
  · have hz := norm_setIntegral_le_of_norm_le_const (f := cellWindow f θ p χ h k)
      (C := 1) hm (fun s _ => by
        rw [Real.norm_eq_abs,cellWindow,tileWindow,abs_of_nonneg (hχ.range _).1]
        exact (hχ.range _).2)
    rw [one_mul] at hz
    exact (cell_lower a hθ hL hh ht ha hχ hN hj hk i).trans
      ((le_abs_self _).trans hz)
  have hx := cell_upper (J := cellRegion θ B h i k) (ψ := fun _ => 1) hh
    (by positivity : 0 ≤ Real.pi/l) zero_le_one
    (fun _ hs => cell_dist B i θ hk hl hp hh (Subset.refl _) hs)
    (fun _ _ => by simp)
  simpa only [setIntegral_const,smul_eq_mul,mul_one,abs_of_nonneg measureReal_nonneg] using hx

end SingleControl.CollarWave
