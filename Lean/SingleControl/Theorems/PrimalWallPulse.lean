module

public import SingleControl.UniformReturnRule
public import SingleControl.Theorems.IncrementSignals
public import SingleControl.EnergyControl
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Applying a uniform translation to a continuous family of strong states -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.PrimalWall
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Multiple Passage WallEvolution DiskControl
open SingleControl.UniformReturn (Commands Window)
open SingleControl.UniformReturn.Bounded (Parameters End translations)
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {ι K : Type} [Fintype ι] [MetricSpace K]
  {a b T ν ε : ℝ} {F : ℝ → H Ω} {w : ι → X Ω}
  {u : ℝ → ι → ℝ → ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

omit [Fintype ι] in
theorem elapsed (h : Commands a b u) (A : C(K,ℝ)) :
    Packet (b-a) (fun k i t => u (A k) i (a+t)) := by
  obtain ⟨s,t,hs,_,ht,hu⟩ := Increments.Controls.comp h A
  have hsub : Icc (s-a) (t-a) ⊆ Ioo 0 (b-a) :=
    Icc_subset_Ioo (sub_pos.mpr hs) (sub_lt_sub_right ht a)
  intro i
  have hc (k : K) : tsupport (fun v => u (A k) i (a+v)) ⊆ Icc (s-a) (t-a) := by
    intro v hv
    have h' : a+v ∈ Icc s t :=
      hu.support k i (tsupport_comp_subset_preimage _ (continuous_const.add continuous_id) hv)
    exact ⟨sub_le_iff_le_add'.mpr h'.1,le_sub_iff_add_le'.mpr h'.2⟩
  refine ⟨fun k => ⟨(hu.smooth k i).comp (contDiff_const.add contDiff_id),
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hc k),(hc k).trans hsub⟩,
    ?_,⟨_,isCompact_Icc,hsub,hc⟩⟩
  intro n
  simp only [iteratedDeriv_comp_const_add]
  exact (hu.joint i n).comp (continuous_fst.prodMk (continuous_const.add continuous_snd))

theorem elapsed_solution (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hab : Window T a b) (h : Commands a b u) (A : C(K,ℝ)) (Y : C(K,X Ω)) (w : ι → X Ω) :
    ∃ U ∈ family K ν (b-a) Y (fun t => F (a+t)) w,
      ∀ k, End ν a b (drive F w (u (A k))) (energy Ω (Y k)) (energy Ω (U k)) := by
  have ha := elapsed h A
  obtain ⟨U,hU⟩ := solve dom hν (sub_pos.mpr hab.2.1)
    (shift_force hab.1 hab.2.1.le hab.2.2 hf) Y w ha
  refine ⟨U,⟨_,ha,hU⟩,?_⟩
  intro k
  obtain ⟨s,hs⟩ := hU k
  exact ⟨s,hs.symm⟩

variable [CompactSpace K] {J : Set (X Ω)} {v : X Ω} {R : ℝ} {hν : 0 < ν}

/-- Uniformity on the compact set of launch states lets the launch time
vary. The control and the continuous strong family use the same solution. -/
theorem jump (dom : Domain Ω Γ) (q : Parameters Ω ν ν R T)
    (hz : energy Ω v ∈ translations dom w hν ν R T) (hJ : IsCompact J)
    (A : C(K,ℝ)) (he : 0 < ε) :
    ∃ δ > 0, ∀ a b, Window T a b → b-a < δ →
    ∀ Y : C(K,X Ω), range Y ⊆ J →
      ∃ U ∈ family K q.ν (b-a) Y (fun t => q.F (a+t)) w,
        dist (project K Ω U) (project K Ω (Y + A • ContinuousMap.const K v)) < ε := by
  have hM : 0 < ‖A‖+1 := by positivity
  obtain ⟨δ,hδ,h⟩ := UniformReturn.Bounded.available_iff.mp hz _
    (hJ.image (energy Ω).continuous) _ ε hM he
  refine ⟨δ,hδ,?_⟩
  intro a b hab hd Y hY
  have hq := hν.trans_le q.band.1
  obtain ⟨u,hu,hr⟩ := h a b hab hd
  obtain ⟨U,hU,hs⟩ := elapsed_solution dom hq q.mem hab hu A Y w
  refine ⟨U,hU,(ContinuousMap.dist_lt_iff he).mpr ?_⟩
  intro k
  have hA : |A k| ≤ ‖A‖+1 := (A.norm_coe_le_norm k).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨y,hy,hy'⟩ := hr (A k) hA q _ (mem_image_of_mem _ (hY (mem_range_self k)))
  rw [hy.unique (hs k) dom hq hab (UniformReturn.Bounded.drive_mem q w hu _)] at hy'
  change dist (energy Ω (U k)) (energy Ω (Y k + A k • v)) < ε
  rwa [map_add,map_smul]

end SingleControl.Theorems.PrimalWall
