module
public import SingleControl.InteriorBridgeSwitch

/-! # Continuous control families with arbitrary bounded-domain profiles -/

@[expose] public noncomputable section
namespace SingleControl.InteriorBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Approximation Planar.Approximation.Bounded
open Planar.WallData Planar.FreeControl Planar.Interior.Multiple
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Wall dom}
  {ι Q : Type} [Fintype ι] [MetricSpace Q] {P : Profiles c ι}
  {ν T a b ε : ℝ} {F : ℝ → H Ω} {x : Solenoidal Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

private theorem select_window (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) {D : Set (TestSpace Ω)} (hD : IsCompact D) (hε : 0 < ε) :
    ∃ b ∈ Ioo 0 T, ∃ A : C(Solenoidal Ω,X Ω),
      (∀ z ∈ D, dist (A (comparison dom b z)) (reconstruction dom.curl_bijective z.val) < ε) ∧
      ∀ v : Solenoidal Ω, ∃ e : EnergyVelocity Ω ν (T-b) v.val (fun r => F (b+r)),
        val Ω (A v) = e.U (T-b) := by
  let i := (reconstruction dom.curl_bijective).toContinuousLinearMap.comp (TestSpace Ω).subtypeL
  obtain ⟨S,hS,_,hdiag⟩ := FreeControl.lemma_A_1_iii dom hν hT.le hf
  obtain ⟨δ,hδ,hd⟩ := hdiag (i '' D) (hD.image i.continuous) ε hε
  obtain ⟨b,hb,hb'⟩ := switch hT hδ
  obtain ⟨A,hA⟩ := FreeControl.lemma_3_2_i dom hν hf hb.1.le hb.2 le_rfl
  refine ⟨b,hb,A,?_,fun v => (hA v).1⟩
  intro z hz
  obtain ⟨e,he⟩ := (Link.positive hb.2).mp (hS b T hb.1.le hb.2.le le_rfl (i z))
  have ha : A (comparison dom b z) = S T b (i z) :=
    val_injective dom.isOpen (((hA (comparison dom b z)).2 e).trans he.symm)
  rw [ha]
  exact hd b T hb.1.le hb.2.le le_rfl hb' _ ⟨z,hz,rfl⟩

private theorem selected (hν : 0 < ν) (hf : MemLp F 2 τ) (hb : b ∈ Ioo 0 T)
    (hu : Hypothesis P ν T x F) {D : Set (TestSpace Ω)} (hD : TestSet D)
    (A : C(Solenoidal Ω,X Ω))
    (hA : ∀ v : Solenoidal Ω, ∃ e : EnergyVelocity Ω ν (T-b) v.val (fun r => F (b+r)),
      val Ω (A v) = e.U (T-b)) (hε : 0 < ε) :
    ∃ a ∈ Ioo 0 b, ∃ α : D → ι → ℝ → ℝ, SignalsOn T a b α ∧ ∃ y : C(D,X Ω),
      ∀ p, Run P ν a T x F (α p) (val Ω (y p)) ∧
        dist (y p) (A (comparison dom b p.val)) < ε := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD.1
  let Z : C(D,Solenoidal Ω) := ⟨fun z => comparison dom b z,
    (comparison dom b).continuous.comp continuous_subtype_val⟩
  have hc : Continuous (fun U : C(D,Solenoidal Ω) => A.comp U) :=
    ContinuousMap.continuous_postcomp A
  obtain ⟨γ,hγ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := Z)) _ hε
  obtain ⟨a,ha,α,hα,h⟩ := hu b hb γ hγ D hD
  have hs := hα.extend ha.1 hb.2
  obtain ⟨U,hU⟩ := switched hν hf ha hb hs P x
  have hu' (p : D) : Run P ν a b x F (α p) (U p).val ∧ dist (U p) (Z p) < γ := by
    obtain ⟨v,hv,he⟩ := h p
    have hvel := hU p v hv
    rw [hvel] at hv he
    exact ⟨hv,by rw [Subtype.dist_eq,dist_eq_norm]; exact he⟩
  have hd' := hd ((ContinuousMap.dist_lt_iff hγ).mpr (fun p => (hu' p).2))
  refine ⟨a,ha,α,hα,A.comp U,fun p => ⟨?_,(ContinuousMap.dist_lt_iff hε).mp hd' p⟩⟩
  obtain ⟨e,he⟩ := hA (U p)
  rw [ContinuousMap.comp_apply,he]
  exact preserve hν hf ha hb (point_signals hs p) (hu' p).1 e

/-- Continuous families in Proposition 3.3. Each coefficient is supported in the
same closed interior time window. All time derivatives
depend continuously on the parameter in the uniform norm. -/
theorem write_family [CompactSpace Q] (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 τ)
    (hu : Hypothesis P ν T x F) (v : C(Q,X Ω)) (hε : 0 < ε) :
    ∃ b ∈ Ioo 0 T, ∃ a ∈ Ioo 0 b, ∃ α : Q → ι → ℝ → ℝ, SignalsOn T a b α ∧
      ∃ y : C(Q,X Ω), (∀ p, Run P ν a T x F (α p) (val Ω (y p))) ∧
        (⨆ p, ENNReal.ofReal ‖y p - v p‖) < ENNReal.ofReal ε := by
  let i := (reconstruction dom.curl_bijective).toContinuousLinearMap.comp (TestSpace Ω).subtypeL
  have hi : DenseRange i := dense_reconstruction _ (TestSpace Ω) (testSpace_dense dom.isOpen)
  have he := half_pos hε
  have hh := half_pos he
  have hq := half_pos hh
  obtain ⟨w,hD,hw⟩ := finite_lift i hi v hh
  let D := range w
  let wk : C(Q,D) := ⟨fun p => ⟨w p,p,rfl⟩,w.continuous.subtype_mk _⟩
  obtain ⟨b,hb,A,hnear,hA⟩ := select_window dom hν hT hf hD.1 hq
  obtain ⟨a,ha,α,hα,y,hy⟩ := selected hν hf hb hu hD A hA hq
  refine ⟨b,hb,a,ha,α ∘ wk,?_,y.comp wk,fun p => (hy (wk p)).1,?_⟩
  · refine ⟨fun p => hα.smooth (wk p),fun p => hα.support (wk p),fun j n => ?_⟩
    obtain ⟨g,hg⟩ := hα.continuous j n
    exact ⟨g.comp wk,fun p => hg (wk p)⟩
  refine lt_of_le_of_lt (b := ENNReal.ofReal (ε/2)) (iSup_le fun p => ?_)
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
  have h₁ : dist (y (wk p)) (i (w p)) < ε/2/2 :=
    (dist_triangle _ (A (comparison dom b (w p))) _).trans_lt
      ((add_lt_add (hy (wk p)).2 (hnear _ (wk p).property)).trans_eq (add_halves _))
  rw [← dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal ((dist_triangle _ (i (w p)) _).trans_lt
    ((add_lt_add h₁ (hw p)).trans_eq (add_halves _))).le

end SingleControl.InteriorBridge
