module
public import SingleControl.InteriorBridgeMatching
public import SingleControl.Theorems.ProjectedFields

/-! # Proposition 3.3 on a bounded domain

Only a sequence of available switch times tending to the terminal time is needed.
The family proof first fixes a compact set of test vorticities, then chooses a
time from that sequence, and only then chooses the error at that time.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

/-- Select a late time at which the given property holds. No monotonicity is needed. -/
theorem SingleControl.select_switch_time {T δ : ℝ} {P : ℝ → Prop}
    (h : ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 T) ∧ ∀ n, t n ∈ Ioo 0 T ∧ P (t n))
    (hδ : 0 < δ) : ∃ b ∈ Ioo 0 T, P b ∧ T - b < δ := by
  obtain ⟨t, ht, hgood⟩ := h
  obtain ⟨n, hn⟩ := (ht.eventually_const_lt (sub_lt_self T hδ)).exists
  exact ⟨t n, (hgood n).1, (hgood n).2, by linarith only [hn]⟩

namespace SingleControl.InteriorBridge.Sequence
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Approximation Planar.Approximation.Bounded
open Planar.WallData Planar.FreeControl Planar.Interior.Multiple
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Wall dom}
  {ι Q : Type} [Fintype ι] [MetricSpace Q] {P : Profiles c ι}
  {ν T a b ε : ℝ} {F : ℝ → H Ω} {x : Solenoidal Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- Uniform approximation of the reconstructed comparison family at one switch.
All controls share a support window and are continuous in every time derivative. -/
def AtSwitch (P : Profiles c ι) (ν T : ℝ) (x : Solenoidal Ω) (F : ℝ → H Ω) (b : ℝ) : Prop :=
    ∀ γ : ℝ, 0 < γ → ∀ K : Set (TestSpace Ω), TestSet K →
      ∃ a ∈ Ioo 0 b, ∃ α : K → ι → ℝ → ℝ, SignalsOn T a b α ∧
        ∃ v : K → H Ω, (∀ w, Run P ν a b x F (α w) (v w)) ∧
          (⨆ w, ENNReal.ofReal ‖v w - val Ω
            (reconstruction dom.curl_bijective w.val.val)‖) < ENNReal.ofReal γ

/-- The time sequence is chosen before the tolerance and the compact test family. -/
def Along (P : Profiles c ι) (ν T : ℝ) (x : Solenoidal Ω) (F : ℝ → H Ω) : Prop :=
  ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 T) ∧
    ∀ n, t n ∈ Ioo 0 T ∧ AtSwitch P ν T x F (t n)

private theorem select_window (dom : Domain Ω Γ) {c : Wall dom} {P : Profiles c ι} (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (hu : Along P ν T x F) {D : Set (TestSpace Ω)} (hD : IsCompact D) (hε : 0 < ε) :
    ∃ b ∈ Ioo 0 T, AtSwitch P ν T x F b ∧ ∃ A : C(Solenoidal Ω,X Ω),
      (∀ z ∈ D, dist (A (comparison dom b z)) (reconstruction dom.curl_bijective z.val) < ε) ∧
      ∀ v : Solenoidal Ω, ∃ e : EnergyVelocity Ω ν (T-b) v.val (fun r => F (b+r)),
        val Ω (A v) = e.U (T-b) := by
  let i := (reconstruction dom.curl_bijective).toContinuousLinearMap.comp (TestSpace Ω).subtypeL
  obtain ⟨S,hS,_,hdiag⟩ := FreeControl.lemma_A_1_iii dom hν hT.le hf
  obtain ⟨δ,hδ,hd⟩ := hdiag (i '' D) (hD.image i.continuous) ε hε
  obtain ⟨b,hb,hsw,hb'⟩ := select_switch_time hu hδ
  obtain ⟨A,hA⟩ := FreeControl.lemma_3_2_i dom hν hf hb.1.le hb.2 le_rfl
  refine ⟨b,hb,hsw,A,?_,fun v => (hA v).1⟩
  intro z hz
  obtain ⟨e,he⟩ := (Link.positive hb.2).mp (hS b T hb.1.le hb.2.le le_rfl (i z))
  have ha : A (comparison dom b z) = S T b (i z) :=
    val_injective dom.isOpen (((hA (comparison dom b z)).2 e).trans he.symm)
  rw [ha]
  exact hd b T hb.1.le hb.2.le le_rfl hb' _ ⟨z,hz,rfl⟩

private theorem selected (hν : 0 < ν) (hf : MemLp F 2 τ) (hb : b ∈ Ioo 0 T)
    (hu : AtSwitch P ν T x F b) {D : Set (TestSpace Ω)} (hD : TestSet D)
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
  have hp := uniform_tolerance_iff (T := T) (b := b) (Q := D) (ι := ι)
    (fun a α w v => Run P ν a b x F (α w) v)
    (fun w v => ‖v - val Ω (reconstruction dom.curl_bijective w.val.val)‖)
  obtain ⟨a,ha,α,hα,h⟩ := hp.mpr (fun η hη => hu η hη D hD) γ hγ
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
    (hu : Along P ν T x F) (v : C(Q,X Ω)) (hε : 0 < ε) :
    ∃ b ∈ Ioo 0 T, ∃ a ∈ Ioo 0 b, ∃ α : Q → ι → ℝ → ℝ, SignalsOn T a b α ∧
      ∃ y : C(Q,X Ω), (∀ p, Run P ν a T x F (α p) (val Ω (y p))) ∧
        (⨆ p, ENNReal.ofReal ‖y p - v p‖) < ENNReal.ofReal ε := by
  let i := (reconstruction dom.curl_bijective).toContinuousLinearMap.comp (TestSpace Ω).subtypeL
  have hi : DenseRange i := dense_reconstruction _ (TestSpace Ω) (testSpace_dense dom.isOpen)
  have he := half_pos hε
  have hh := half_pos he
  have hq := half_pos hh
  obtain ⟨w,hD,hw⟩ := Theorems.orthogonal_lift i hi v hh
  let D := range w
  let wk : C(Q,D) := ⟨fun p => ⟨w p,p,rfl⟩,w.continuous.subtype_mk _⟩
  obtain ⟨b,hb,hsw,A,hnear,hA⟩ := select_window dom hν hT hf hu hD.1 hq
  obtain ⟨a,ha,α,hα,y,hy⟩ := selected hν hf hb hsw hD A hA hq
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

/-- The same family is continuous in the strong endpoint topology. -/
theorem write_dense (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 τ)
    (hu : Along P ν T x F) : DenseFamilies (attainable P ν T x F) := by
  intro K _ _ v ε hε
  obtain ⟨b,hb,a,ha,α,hα,y,hr,he⟩ := write_family hν hT hf hu v hε
  refine ⟨y,fun p => ⟨a,⟨ha.1,ha.2.trans hb.2⟩,α p,
    (hα.extend ha.1 hb.2).admissible ha.1 hb.2 p,
    fun i => (hα.support p i).trans (Icc_subset_Icc_right hb.2.le),hr p⟩,fun p => ?_⟩
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp
    (lt_of_le_of_lt (le_iSup (fun q => ENNReal.ofReal ‖y q - v q‖) p) he)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Exact matching also includes linearly dependent observations. -/
theorem write_linear (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 τ)
    (hu : Along P ν T x F) (L : X Ω →L[ℝ] E) (v : X Ω) (hε : 0 < ε) :
    ∃ y ∈ attainable P ν T x F, ‖y-v‖ < ε ∧ L y = L v :=
  linear_match (write_dense hν hT hf hu) L v hε

/-- Exact local functional matching with membership in the given neighbourhood. -/
theorem write_nonlinear (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 τ)
    (hu : Along P ν T x F) {U : Set (X Ω)} {v : X Ω} (hU : U ∈ 𝓝 v)
    {G : X Ω → E} (hG : ContDiffOn ℝ 1 G U) (hs : Function.Surjective (fderiv ℝ G v))
    (hε : 0 < ε) :
    ∃ y ∈ attainable P ν T x F, y ∈ U ∧ ‖y - v‖ < ε ∧ G y = G v :=
  nonlinear_near (write_dense hν hT hf hu) hU hG hs hε

end SingleControl.InteriorBridge.Sequence
