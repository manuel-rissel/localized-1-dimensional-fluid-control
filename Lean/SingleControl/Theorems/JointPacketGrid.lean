module
public import SingleControl.SignedRealizationPlan

/-! # Common calibration constants on a finite family of wall tests -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate
open scoped Topology ContDiff

variable {L h u τ l Q s θ t v r M R d T O gain : ℝ} {K K₀ U : Set ℝ}
    {k n : ℤ} {b φ χ ψ : ℝ → ℝ} {f : Frame L}
    {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}
    {dom : Domain Ω Γ} {I : Law p} {F : Finset (Probe I)} {i j : Inlet.Fibre p t}
    {e : Persistent dom B F U} {q : Window B U u} {a : Aligned f c θ}
    {prep : Calibration.Preparation b}

variable {A D N H B₁ : ℝ} {G : LevelGrid K₀ K h}
    {Φ : Inlet.Fibre p t → ℝ → ℝ} {β : ℤ → ℝ}
    {V : Plane → Plane}

variable {C : Inlet.Fibre p t → Prop} {z w : GridSlot p t G}
variable {ι : Type} [Fintype ι] {Ψ : ι → ℝ → ℝ}


theorem GridControls.relax {r' R' : ℝ}
    (hc : GridControls I f θ B χ ψ prep r R G C)
    (h₀ : 0 < r') (h₁ : r' ≤ r) (h₂ : R ≤ R') :
    GridControls I f θ B χ ψ prep r' R' G C := by
  have hm := mul_le_mul_of_nonneg_right h₂ G.pos.le
  refine ⟨⟨hc.1.1.trans h₂,hc.1.2.1.trans h₂,fun s hs => (hc.1.2.2 s hs).trans h₂⟩,?_⟩
  intro i k hk
  obtain ⟨hcell,hd,he⟩ := hc.2 i k hk
  refine ⟨hcell,fun s hs => (hd s hs).trans hm,fun hi => ?_⟩
  obtain ⟨hx,hb⟩ := he hi
  exact ⟨fun s hs => (hx s hs).trans hm,hb.width,h₀,hb.positive,hb.slope.trans h₂,
    h₁.trans hb.mass,h₁.trans hb.central,
    (mul_le_mul_of_nonneg_right h₁ G.pos.le).trans hb.window,hb.target.trans hm⟩

/-- The numerator bounds can differ between the targets. The denominator
floor, slope ceiling and threshold for the mesh are chosen simultaneously. -/
theorem joint_cell_bounds [Live I B j U] (q : Window B U u) (e : Persistent dom B F U)
    (a : Aligned f c θ) (hθ : 0 < θ) (hL : θ + c.L < L)
    (hk : K ⊆ q.levels) (hc : IsCompact K)
    (hp : ∀ i, tsupport (Ψ i) ⊆ B.a j '' q.levels) (hs : ∀ i, ContDiff ℝ ∞ (Ψ i))
    (prep : Calibration.Preparation b) (ht : 0 < τ) (ha : τ < Real.pi)
    (hχ : ShapeJet χ τ M) (hl : 0 < l) (hQ : 0 < Q)
    (hb : ∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q) :
    ∃ r > 0, ∃ R > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ G : LevelGrid K₀ K h, ∀ i,
      GridControls I f θ B χ (testTrace f θ dom B F j u (Ψ i)) prep r R G (q.data e j).C := by
  classical
  have aux (S : Finset ι) : ∃ r > 0, ∃ R > 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ G : LevelGrid K₀ K h, ∀ i ∈ S,
        GridControls I f θ B χ (testTrace f θ dom B F j u (Ψ i)) prep r R G (q.data e j).C := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,one_pos,1,one_pos,Eventually.of_forall fun _ _ _ hi => by simp at hi⟩
    | @insert i S _ ih =>
      obtain ⟨r,hr,R,hR,h₁⟩ := ih
      obtain ⟨r',hr',R',hR',h₂⟩ :=
        cell_bounds (K₀ := K₀) q e a hθ hL hk hc (hp i) (hs i) prep ht ha hχ hl hQ hb
      have hmin := lt_min hr hr'
      refine ⟨_,hmin,_,hR.trans_le (le_max_left R R'),?_⟩
      filter_upwards [h₁,h₂] with h h₁ h₂
      intro G k hmem
      rcases Finset.mem_insert.mp hmem with rfl|hk
      · exact (h₂ G).relax hmin (min_le_right _ _) (le_max_right _ _)
      exact (h₁ G k hk).relax hmin (min_le_left _ _) (le_max_left _ _)
  obtain ⟨r,hr,R,hR,h₁⟩ := aux Finset.univ
  exact ⟨r,hr,R,hR,h₁.mono fun _ hh G i => hh G i (Finset.mem_univ _)⟩

/-- The calibration of each slot uses the full cardinality times the
worst permitted amplitude, including when the list is empty. -/
theorem joint_amplitude_bound {v d : ι → ℝ}
    (hv : ∀ i, Fintype.card ι * O * |v i| ≤ 1) (hd : ∀ i, |d i| ≤ O) :
    |∑ i, d i * v i| ≤ 1 := by
  by_cases h : Fintype.card ι = 0
  · have := Fintype.card_eq_zero_iff.mp h
    simp
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Nat.pos_of_ne_zero h
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((mul_le_mul_iff_right₀ hn).mp ?_)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i : ι, (1:ℝ) := Finset.sum_le_sum fun i _ => by
      rw [abs_mul,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd i) hn.le)
        (abs_nonneg _)).trans (hv i)
    _ = _ := by simp

theorem joint_grid_formula (G : LevelGrid K₀ K h) (χ : ℝ → ℝ) (γ : ι → ℤ → ℝ)
    (d : ι → ℝ) (s : ℝ) :
    ∑ i, d i * gridMultiplier G χ (γ i) s =
      gridMultiplier G χ (fun k => ∑ i, d i * γ i k) s := by
  simp only [gridMultiplier,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

end SingleControl.SignedRealization
