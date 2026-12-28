module

public import SingleControl.CollarUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Uniform constants for the grid normalization on all branches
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

variable {ξ H₁ : ℝ}

variable {ι : Type} {A₀ : ι → ℝ → ℝ} {μ₀ : ℝ → ℝ} {C₀ : Inlet.Fibre p t → Prop}


variable {ψ φ : ℝ → ℝ}

variable {b₁ : ℝ → ℝ} {p₁ : Calibration.Preparation b₁}
  {r₁ R₁ gain B₁ B₂ O : ℝ} {V : Plane → Plane}

open Signed MeasureTheory
variable {χ : ℝ → ℝ} {k : ℤ} {K₀ : Set ℝ}

theorem cell_bounds (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hθ : 0 < θ) (hL : θ + c.L < L) (hk : K ⊆ q.levels) (hc : IsCompact K)
    (hp : tsupport ψ ⊆ B.a j '' q.levels) (hs : ContDiff ℝ ∞ ψ)
    (prep : Calibration.Preparation b₁) (ht : 0 < τ) (ha : τ < Real.pi)
    (hχ : ShapeJet χ τ M) (hl : 0 < l) (hQ : 0 < Q)
    (hb : ∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q) :
    ∃ r > 0, ∃ R > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ G : LevelGrid K₀ K h,
      (1 ≤ R ∧ Real.pi ≤ R ∧
        ∀ s ∈ Ico (0:ℝ) L, |testTrace f θ dom B F j u ψ s| ≤ R) ∧
      ∀ i k, k ∈ G.cells →
        MeasurableSet (cellRegion θ B h i k) ∧
        (∀ s ∈ cellRegion θ B h i k, |s-cellCenter θ B h i k| ≤ R*h) ∧
        Calibration.Bounds h r R (cellSlope f θ B h i k) (prep.M₀ (meshLevel h k))
          (meshLevel h k) (∫ s in cellRegion θ B h i k, cellWindow f θ p χ h k s)
          (∫ s in cellRegion θ B h i k, testTrace f θ dom B F j u ψ s) := by
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨m,hm,_,_,hm'⟩ := prep.mass_bounds (abs_nonneg A)
  obtain ⟨N,hN,hg⟩ := periodic_jet f.length (a.smooth _ (Inlet.inlet_trace p))
    (fullTrace_periodic f θ p.u)
  obtain ⟨P,hP,hp'⟩ := Pulse.Cylinder.periodic_bound f.length
    (copy_smooth q e a hp hs).continuous (fullTrace_periodic _ _ _)
  let r := min m (min B.low (τ/2/N))
  let R := 1 + Real.pi + P + Q + (Real.pi/l) + 2*(Real.pi/l)*P
  have hr : 0 < r := lt_min hm (lt_min B.positive (by positivity))
  have hh₁ : 0 < Real.pi/l := by positivity
  have hh₂ : 0 ≤ 2*(Real.pi/l)*P := by positivity
  have hpi := Real.pi_pos
  have hR : 1 ≤ R := by unfold R;linarith
  have hR' : P ≤ R := by unfold R;linarith
  have hK := hk.trans (q.sub.trans e.inside)
  refine ⟨r,hr,R,zero_lt_one.trans_le hR,Eventually.of_forall fun h G =>
    ⟨⟨hR,by unfold R;linarith,fun s _ => (hp' s).trans hR'⟩,?_⟩⟩
  intro i k hcell
  have hv := G.keep _ hcell (level_center G.pos k)
  have hk' := (G.keep _ hcell).trans hK
  have hd : cellSlope f θ B h i k ∈ Icc l Q := by
    rw [cellSlope,cellCenter,branch_slope a (hK hv)]
    exact hb _ _ hv
  have hm₁ : |meshLevel h k| ≤ |A| := (hA _ hv).trans (le_abs_self A)
  refine ⟨cell_measured _ _ _ hk',fun s h₀ => ?_,G.pos,hr,hl.trans_le hd.1,
    hd.2.trans (by unfold R;linarith),(min_le_left _ _).trans (hm' _ hm₁).1,
    ?_,?_,?_⟩
  · exact (cell_dist B i θ hK hl (fun v hv => (hb i v hv).1) G.pos (G.keep _ hcell) h₀).trans
      (mul_le_mul_of_nonneg_right (by unfold R;linarith) G.pos.le)
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
      ((hK hv).1.le.trans (le_abs_self _))
  · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) G.pos.le).trans
      (cell_lower a hθ hL G.pos ht ha hχ hN hg hk' i)
  exact (cell_size hθ hL hk e hl hb hP (fun s _ => hp' s) G i hcell).trans
    (mul_le_mul_of_nonneg_right (by unfold R;linarith) G.pos.le)

end SingleControl.CollarWave
