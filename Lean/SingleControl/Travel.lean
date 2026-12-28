module
public import SingleControl.LegSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Simultaneous transport along a compact tube by the nonlinear wall equations -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
open SingleControl.Reset

variable {Ω Γ I K K' : Set Plane} {u v : Plane → ℝ}
  {Y : Extension.Flow K u} {Z : Extension.Flow K' v}
  {a b c δ σ T M M' N d R ν q θ ι β : ℝ} {P : Set (Drive Ω T)}
  {x y z : Scalar Ω}

variable {G J : RunLeg Ω} {n : ℕ} {F : ℝ → H Ω}

open SingleControl.Chart Metric

variable {C E H₀ : Set Plane} {η r L S : ℝ}

/-- Each relative tube width allows all sufficiently small positive amplitudes. -/
def PairReady (Y : Extension.Flow K u) (Z : Extension.Flow K' v)
    (G J : ℝ → RunLeg Ω) (E : Set Plane) : Prop :=
  ∀ R : ℝ, Ω ⊆ closedBall (0:Plane) R →
    ∀ U : Set Plane, IsOpen U → E ⊆ U → ∀ d > 0, ∀ θ > 0,
      ∀ᶠ σ : ℝ in 𝓝[>] 0,
        Ready (G σ) (frontier Ω ∩ U) R d (posPath Y Z σ) (θ*σ^3) ∧
        ReturnReady (J σ) (frontier Ω ∩ U) R d (negPath Y σ) (θ*σ^3)

/-- The input test, energy radius and pointwise error can all vary across the family. -/
def Transports (G J : RunLeg Ω) (P : Set (Drive Ω T)) (a : ℝ) (ds : List (ℝ × ℝ))
    (C H₀ : Set Plane) (back : Plane → Plane) (r M M' N L η : ℝ) :=
  ∀ F ∈ P, ∀ x : Scalar Ω, ‖x‖ ≤ N →
    (∃ z, Played G J (⇑F) a x ds z) ∧
    ∀ z, Played G J (⇑F) a x ds z →
      ∀ f, Sample H₀ f M L → ∀ B ε : ℝ, 0 ≤ ε →
        Tracks (thickening r C) x f B M ε →
        Tracks (back ⁻¹' C) z (f ∘ back) (B+η) M' (ε+η)

variable {G' J' : ℝ → RunLeg Ω}

theorem PairReady.transport (h : PairReady Y Z G' J' E)
    (dom : Domain Ω Γ) (hz : Z.Z ∈ sources Ω E)
    (he : IsClosed E) (hw : E ⊆ frontier Ω) (hne : E.Nonempty)
    (hc : IsCompact C) (hh : IsClosed H₀) (hi : H₀ ⊆ Ω)
    (hp : ∀ t ∈ Icc (0:ℝ) S, ∀ x ∈ C, Z.Φ t x ∉ E)
    (hS : 0 < S) (hP : IsCompact P) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hM : 0 ≤ M) (N L : ℝ) (hη : 0 < η) (hι : 0 < ι) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, 0 < width S n ∧ width S n < ι ∧
      ∃ ds, List.length ds = n ∧ Valid ds ∧ Ends a ds < b ∧
        ∃ M' ≥ M, Transports (G' (width S n)) (J' (width S n)) P a ds C H₀ (Z.Φ (-S))
          r M M' N L η := by
  obtain ⟨R,U,hU,hEU,r₀,hr₀,d,hd,hg⟩ := guard_exists Y Z dom hz he hw hne hc hh hi hp
  obtain ⟨K,hK,hk⟩ := label_lipschitz Y Z S R
  have hr' := lt_min hr₀ hr
  obtain ⟨θ,hθ,hm⟩ := choose_mesh hS hr' hd hη K L
  have h₁ := (width_right hS).eventually (h R hg.1 U hU hEU d hd θ hθ)
  filter_upwards [hm,h₁,(width_zero S).eventually (gt_mem_nhds hι)] with n hn hs hσ
  obtain ⟨ds,hlen,hval,hend,M',hm',h'⟩ := schedule dom hP ha hab hb hs.1 hs.2 n hM N
  have hg' : Guard Y Z Ω (frontier Ω ∩ U) C H₀ S R (min r₀ r) d :=
    ⟨hg.1,fun t ht x hx s hs' => hg.2 t ht x (thickening_mono (min_le_left _ _) C hx)
      s ⟨hs'.1,hs'.2.trans (min_le_left _ _)⟩⟩
  refine ⟨hn.width_pos,hσ,ds,hlen,hval,hend,M',hm',?_⟩
  intro F hf x hx
  obtain ⟨h₀,hz'⟩ := h' F hf x hx
  refine ⟨h₀,?_⟩
  intro z hz₀ f hsample B ε hε hx'
  exact (hz' z hz₀).read hg' ⟨hK,hk⟩ hsample hn hε
    (hx'.restrict (thickening_mono (min_le_right _ _) C))

end SingleControl.Reversal
