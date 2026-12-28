module
public import SingleControl.Theorems.PrimalTorus
public import SingleControl.Theorems.IncrementTorus
public import SingleControl.Theorems.SequencePeriodic

/-! # Gluing a uniform energy increment to the free prefix -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.PrimalTorus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open PhysicalObservations (realization representativeField)
open ForcedEvolution (phase solution_restrict)
open ControlFoundations.WeakGluing (join join_solution join_terminal join_left join_right)
open Planar.Approximation (SignalsOn)
open Planar.Approximation.Periodic (M)
open Planar.FiniteControls (total)
open Planar.FixedMean
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder

variable {ι : Type} [Fintype ι] {G : ι → C(Torus,Registry.Plane)}
  {ν T a b ε : ℝ} {f : ℝ → L2} {x : L2} {K : Type} [TopologicalSpace K]

omit [Fintype ι] in
theorem common_support {α : K → ι → ℝ → ℝ} (T : ℝ) (h : Increments.Controls a b α) :
    SignalsOn T a b α ∧ ∀ p i, tsupport (α p i) ⊆ Ioo a b := by
  obtain ⟨s,t,hs,_,ht,hα⟩ := h
  have hsub p i := (hα.support p i).trans (Icc_subset_Ioo hs ht)
  refine ⟨⟨hα.smooth,fun p i => (hsub p i).trans Ioo_subset_Icc_self,?_⟩,hsub⟩
  intro i n
  let F : C(K × Icc (0:ℝ) T,ℝ) := ⟨fun x => iteratedDeriv n (α x.1 i) x.2,
    (hα.joint i n).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  exact ⟨F.curry,fun _ _ => rfl⟩

theorem prefix_join {α : ι → ℝ → ℝ} {u v : ℝ → L2}
    (ha : 0 < a) (hab : a < b) (hb : b ≤ T) (hu : Solution ν T x f u)
    (hs : ∀ i, tsupport (α i) ⊆ Ioo a b)
    (hv : Solution ν (b-a) (u a) (fun r => total f G α (a+r)) v) :
    Solution ν b x (total f G α) (join a u v) ∧ join a u v b = v (b-a) := by
  have hd := sub_pos.mpr hab
  have h := join_solution ha hd (solution_restrict hu (hab.le.trans hb)) hv
  have he : join a f (fun r => total f G α (a+r)) = total f G α := by
    funext t
    rcases le_or_gt t a with ht|ht
    · have hz (i : ι) : α i t = 0 :=
        image_eq_zero_of_notMem_tsupport fun h' => ht.not_gt (hs i h').1
      simp [join_left _ _ ht,total,hz]
    · rw [join_right _ _ ht,add_sub_cancel]
  have ht := join_terminal a (b-a) hd u v
  rw [he,add_sub_cancel] at h
  rw [add_sub_cancel] at ht
  exact ⟨h,ht⟩

/-- Choose a start after the translation scale is fixed. Its incident
state differs arbitrarily little in energy from the free state at b. -/
theorem start_near {u : ℝ → L2} (hu : Solution ν T x f u)
    (hb : b ∈ Ioo 0 T) {δ : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ a ∈ Ioo 0 b, b-a < δ ∧ ordinaryL2Norm (u a - u b) < ε := by
  have h := (hu.continuous.continuousAt (Icc_mem_nhds hb.1 hb.2)).tendsto
  have he := (h.sub_const (u b)).norm.const_mul period
  rw [sub_self,norm_zero,mul_zero] at he
  obtain ⟨q,_,hq,ht⟩ := exists_seq_strictMono_tendsto' hb.1
  have hd := (ht.const_sub b)
  rw [sub_self] at hd
  obtain ⟨n,hn⟩ := ((hd.eventually (gt_mem_nhds hδ)).and
    ((he.comp ht).eventually (gt_mem_nhds hε))).exists
  exact ⟨q n,hq n,hn⟩

theorem physical_triangle (y u w z : L2) :
    ordinaryL2Norm (y-z) ≤ ordinaryL2Norm (y-(u+(z-w))) + ordinaryL2Norm (u-w) := by
  simp only [ordinaryL2Norm,← mul_add]
  apply mul_le_mul_of_nonneg_left _ period_pos.le
  calc
    _ = ‖(y-(u+(z-w))) + (u-w)‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _

end SingleControl.Theorems.PrimalTorus
