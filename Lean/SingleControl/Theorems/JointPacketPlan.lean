module
public import SingleControl.Theorems.JointPacketCommon

/-! # A single physical passage for the whole family of calibrated wall tests -/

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

/-- All the tests use this very same applied pair of words. -/
structure JointGridTrial (tube : Tube f Ω E δ) (v₀ : Setup f c p I.φ)
    (a : Aligned f c v₀.θ) (band : Band f (interior Ω) E δ R₀)
    (q : Window B U u) (e : Persistent dom B F U) (j : Inlet.Fibre p t) [Live I B j U]
    (m : Cut.OutwardLift p v₀.Y₀) (K : Set ℝ) (α : ℝ) (b₀ : ↥F → ℝ)
    (τ M N : ℝ) (prep : Calibration.Preparation b) (Ψ : ι → ℝ → ℝ) (χ : ℝ → ℝ)
    (gain r R B₂ J O : ℝ) (W G : List (Leg q.levels)) (T D h : ℝ) where
  sources : JointSources tube v₀ q e j (p.u '' (⋃ i, tsupport (Ψ i))) K prep Ψ χ
    τ T (gain*h) M gain r R B₂ J O
  applied : Applied dom p I v₀.Y₀ f v₀.θ B K (q.data e j).C m
    (W.map (q.run e a band (gain*h))) (G.map (q.run e a band (gain*h)))
    α b₀ τ T (gain*h) M N
  estimates : ∀ C ≥ D, Calibrated dom c p I v₀.Y₀ f E δ B₂ v₀.θ B K (q.data e j).C τ T M
    gain h C ((α+1)*T*(gain*h)) (applied.v.operator dom.isOpen)

structure JointGridPlan (tube : Tube f Ω E δ) (v₀ : Setup f c p I.φ)
    (a : Aligned f c v₀.θ) (band : Band f (interior Ω) E δ R₀)
    (q : Window B U u) (e : Persistent dom B F U) (j : Inlet.Fibre p t) [Live I B j U]
    (m : Cut.OutwardLift p v₀.Y₀) (K : Set ℝ) (α : ℝ) (b₀ : ↥F → ℝ)
    (τ M N : ℝ) (prep : Calibration.Preparation b) (Ψ : ι → ℝ → ℝ) (χ : ℝ → ℝ)
    (gain r R B₂ J O : ℝ) : Prop where
  inlet : ∀ i, Inlet.Trace c (copies dom B F j u (Ψ i))
  bump : ∃ H, ShapeJet χ τ H
  gain_ge_one : 1 ≤ gain
  floor : 0 < r
  ceiling : 0 < R
  size : 0 ≤ B₂
  decay : 0 ≤ J
  scale : 1 ≤ M
  height : α ∈ Ioc (0:ℝ) 1
  cells : ∀ᶠ T : ℝ in 𝓝[>] 0, ∃ (W G : List (Leg q.levels)) (D : ℝ),
    0 ≤ D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      Nonempty (JointGridTrial tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ
        gain r R B₂ J O W G T D h)

theorem JointGridPlan.gain_pos [Live I B j U]
    (plan : JointGridPlan tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ gain r R B₂ J O) :
    0 < gain :=
  zero_lt_one.trans_le plan.gain_ge_one

theorem joint_grid_plan_family [Live I B j U]
    (tube : Tube f Ω E δ) (fam : Family m q e a band j K τ l Q α b₀ M N)
    (hθ : 0 < v₀.θ) (hL : v₀.θ + c.L < L)
    (hc₀ : IsCompact K₀) (hi : K₀ ⊆ interior K) (hp : ∀ i, tsupport (Ψ i) ⊆ B.a j '' K₀)
    (hs : ∀ i, ContDiff ℝ ∞ (Ψ i)) (prep : Calibration.Preparation b)
    (ht : 0 < τ) (ha : τ < Real.pi) (O : ℝ) :
    ∃ χ gain r R B₂ J,
      JointGridPlan tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ gain r R B₂ J O := by
  have hq := hi.trans (interior_subset.trans (fam.sub.trans (q.sub.trans e.inside)))
  have hc : IsCompact (⋃ i, tsupport (Ψ i)) :=
    isCompact_iUnion fun i => (hc₀.image_of_continuousOn
      ((B.smooth j).continuousOn.mono hq)).of_isClosed_subset (isClosed_tsupport _) (hp i)
  let S := p.u '' (⋃ i, tsupport (Ψ i))
  have hsub : S ⊆ K₀ := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hx⟩ := mem_iUnion.mp hx
    obtain ⟨v,hv,rfl⟩ := hp i hx
    rwa [B.right _ (hq hv)]
  have hp' (i : ι) : tsupport (Ψ i) ⊆ B.a j '' S := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := hp i hx
    exact ⟨v,⟨_,mem_iUnion.mpr ⟨i,hx⟩,B.right _ (hq hv) j⟩,rfl⟩
  obtain ⟨χ,Z,hχ,r,hr,R,hR,B₂,hB,J,hJ,gain,hgain,hg'⟩ :=
    joint_sources tube q e a hθ hL fam.sub fam.compact (hc.image p.smooth_u.continuous)
      (hsub.trans hi) hp' hs prep ht ha fam.floor fam.ceiling fam.reciprocal fam.slopes O
  have hg := zero_lt_one.trans_le hgain
  refine ⟨χ,gain,r,R,B₂,J,fun i => (stable_window e q j).trace (hs i)
    ((hp i).trans (image_mono (hi.trans (interior_subset.trans fam.sub)))),⟨Z,hχ⟩,hgain,hr,hR,hB,hJ,fam.one,fam.ap,?_⟩
  filter_upwards [fam.all,eventually_small] with T hwords hT
  obtain ⟨W,G,hG⟩ := hwords
  obtain ⟨D,hD,hd⟩ := calibrated tube dom hB hT.1 (zero_lt_one.trans_le fam.one)
    hg fam.curvature
  refine ⟨W,G,D,hD,?_⟩
  filter_upwards [hd,(scale_down hg).eventually hG,hg' T hT] with h hcal hep htiles
  obtain ⟨d⟩ := hep
  obtain ⟨src⟩ := htiles
  exact ⟨⟨src,d,fun _ hC => hcal d hC⟩⟩

/-- Choose the admissible interval before the finite list, then the gain
and the shared shape before the accuracy parameter and the fine meshes. -/
theorem joint_grid_plan
    (tube : Tube f Ω E δ) (v₀ : Setup f c p I.φ)
    (a : Aligned f c v₀.θ) (band : Band f (interior Ω) E δ R₀)
    (hθ : 0 < v₀.θ) (hL : v₀.θ + c.L < L)
    (q : Window B U u) (e : Persistent dom B F U) (j : Inlet.Fibre p t) [Live I B j U]
    (ht : 0 < τ) (ha : 2*τ < Real.pi) :
    ∃ r s, u ∈ Ioo r s ∧ Ioo r s ⊆ q.levels ∧
    ∀ {ι : Type} [Fintype ι] (Ψ : ι → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (Ψ i)) →
    (∀ i, tsupport (Ψ i) ⊆ B.a j '' Ioo r s) →
    ∀ {b : ℝ → ℝ} (prep : Calibration.Preparation b) (O : ℝ),
      ∃ (m : Cut.OutwardLift p v₀.Y₀) (K : Set ℝ) (α : ℝ) (b₀ : ↥F → ℝ)
        (χ : ℝ → ℝ) (M N gain lo hi B₂ J : ℝ),
        JointGridPlan tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ gain lo hi B₂ J O := by
  obtain ⟨m,L₀,L₁,l,Q,α,b₀,M,N,hu,hfam⟩ := q.family e a band v₀.lift j ht ha
  obtain ⟨r,hr,hr'⟩ := exists_between hu.1
  obtain ⟨s,hs,hs'⟩ := exists_between hu.2
  have hi : Icc r s ⊆ interior (Icc L₀ L₁) := by
    rw [interior_Icc]
    exact fun _ hv => ⟨hr.trans_le hv.1,hv.2.trans_lt hs'⟩
  refine ⟨r,s,⟨hr',hs⟩,Ioo_subset_Icc_self.trans
    ((hi.trans interior_subset).trans hfam.sub),?_⟩
  intro ι _ Ψ hψ hp b prep O
  obtain ⟨χ,hχ⟩ := joint_grid_plan_family tube hfam hθ hL isCompact_Icc hi
    (fun i => (hp i).trans (image_mono Ioo_subset_Icc_self)) hψ prep ht (by linarith) O
  exact ⟨m,_,α,b₀,χ,M,N,hχ⟩

end SingleControl.SignedRealization
