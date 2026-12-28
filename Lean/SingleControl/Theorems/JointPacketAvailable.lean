module
public import SingleControl.Theorems.JointPacketFamily
public import SingleControl.JointSeparation
public import SingleControl.Theorems.AngleDirect

/-! # From joint physical plans to availability and a family of common clocks -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate SingleControl.Cone.Passive
open scoped Topology ContDiff

variable {Ω E Γ : Set Plane} {dom : Domain (interior Ω) Γ}
    {c : Arcs (interior Ω) Γ} {p : Densities c} {I : Law p}
    {L δ t h u τ T M N α l Q gain r R B₁ B₂ J O R₀ D A : ℝ}
    {K K₀ U : Set ℝ} {φ b ψ χ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f Ω E δ} {v₀ : Setup f c p I.φ}
    {B : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B F U} {q : Window B U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior Ω) E δ R₀}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ} {Φ : Inlet.Fibre p t → ℝ → ℝ} {G : LevelGrid K₀ K h}
variable {ι : Type} [Fintype ι] {Ψ : ι → ℝ → ℝ}
open SingleControl.WavePacket SingleControl.WavePacket.Word
open SingleControl.Pulse
open scoped InnerProductSpace
variable [Live I B j U] {W G : List (Leg q.levels)} {η : ℕ → ℝ}
  {plan : JointGridPlan tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ gain r R B₂ J O}
  {a₀ b₁ S : ℝ}


theorem JointGridPlan.component
    (plan : JointGridPlan tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ gain r R B₂ J O)
    (i : ι) :
    GridPlan tube v₀ a band q e j m K α b₀ τ M N prep (Ψ i) gain r R B₂ J
      (Fintype.card ι * O) := by
  refine ⟨plan.gain_pos,plan.floor,plan.ceiling,plan.size,plan.decay,plan.scale,plan.height,?_⟩
  filter_upwards [plan.cells] with T hT
  obtain ⟨W,G,D,hD,hd⟩ := hT
  refine ⟨W,G,D,hD,?_⟩
  filter_upwards [hd] with h hh
  obtain ⟨d⟩ := hh
  exact ⟨⟨d.sources.source i,d.applied,d.estimates⟩⟩

def JointPlans (tube : Tube f Ω E δ) (v₀ : Setup f c p I.φ)
    (a : Aligned f c v₀.θ) (band : Band f (interior Ω) E δ R₀)
    (q : Window B U u) (e : Persistent dom B F U) (j : Inlet.Fibre p t) [Live I B j U]
    (τ : ℝ) (Ψ : ι → ℝ → ℝ) : Prop :=
  ∀ {b : ℝ → ℝ} (prep : Calibration.Preparation b) (O : ℝ),
    ∃ (m : Cut.OutwardLift p v₀.Y₀) (K : Set ℝ) (α : ℝ) (b₀ : ↥F → ℝ)
      (χ : ℝ → ℝ) (M N gain lo hi B₂ J : ℝ),
      JointGridPlan tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ gain lo hi B₂ J O

/-- The clock can be chosen for a whole compact coefficient family. -/
theorem JointPlans.clocks
    (plans : JointPlans tube v₀ a band q e j τ Ψ)
    {P : Type} [TopologicalSpace P] [CompactSpace P] {β : ι → P → ℝ → ℝ}
    (hc : ∀ i, Continuous (fun z : P × ℝ => β i z.1 z.2))
    (ha : 0 < a₀) (hb : b₁ < S) (hab : a₀ < b₁) :
    ∃ O ≥ 0, (∀ i x, ∀ t ∈ Icc a₀ b₁, |β i x t| ≤ O) ∧
    ∃ (b : ℝ → ℝ) (prep : Calibration.Preparation b)
      (m : Cut.OutwardLift p v₀.Y₀) (K : Set ℝ) (α : ℝ) (b₀ : ↥F → ℝ)
      (χ : ℝ → ℝ) (M N gain lo hi B₂ J : ℝ)
      (plan : JointGridPlan tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ gain lo hi B₂ J O),
      ∀ᶠ T : ℝ in 𝓝[>] 0, ∃ (W G : List (Leg q.levels)) (D : ℝ), 0 ≤ D ∧
        Nonempty (JointClock plan W G T D S a₀ b₁) := by
  obtain ⟨O,hO,hO'⟩ := joint_coefficient_bound hc a₀ b₁
  obtain ⟨b,prep⟩ := grid_preparation
  obtain ⟨m,K,α,b₀,χ,M,N,gain,lo,hi,B₂,J,plan⟩ := plans prep O
  exact ⟨O,hO,hO',b,prep,m,K,α,b₀,χ,M,N,gain,lo,hi,B₂,J,plan,plan.timed_sequence ha hb hab⟩

theorem JointPlans.available (plans : JointPlans tube v₀ a band q e j τ Ψ) (i : ι) :
    JointWall.Available dom c v₀.Y₀ I.φ (copies dom B F j u (Ψ i)) := by
  obtain ⟨b,prep⟩ := grid_preparation
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,p₀⟩ := plans prep 1
  have ht := p₀.inlet i
  refine on_grid_by_estimate (q := q) (e := e) (τ := τ)
    tube v₀ a band _ ht (Cone.Inlet.trace_Lp ht).coeFn_toLp ?_
  intro b prep O
  obtain ⟨m,K,α,b₀,χ,M,N,gain,lo,hi,B₂,J,plan⟩ := plans prep (O / Fintype.card ι)
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  have h := plan.component i
  rw [mul_div_cancel₀ _ hcard] at h
  exact ⟨m,K,α,b₀,M,N,gain,lo,hi,B₂,J,h⟩

/-- The endpoint conclusion uses the existing finite extension theorem
on projections of the joint plans. -/
theorem JointPlans.availableList {n : ℕ} {Ψ : Fin n → ℝ → ℝ}
    (plans : JointPlans tube v₀ a band q e j τ Ψ) :
    Reflection.AvailableList dom c v₀.Y₀ I.φ (fun i => copies dom B F j u (Ψ i)) := by
  obtain ⟨b,prep⟩ := grid_preparation
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,p₀⟩ := plans prep 1
  exact Reflection.available_list_of_available v₀.lift I.trace p₀.inlet plans.available

end SingleControl.SignedRealization
