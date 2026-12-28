module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Approximation.TorusControls
public import Planar.ContinuousControls.Reach
public import Planar.TorusCriterion.Control

/-! # The periodic approximation hypothesis (3.5) from family jumps

At the end of the free trajectory, approximate its mean-free part by
one smooth field. Subtract that same field from every target variation.
The family jump then gives a common starting time and jointly continuous
smooth controls, which are translated to the original physical interval.
-/

@[expose] public noncomputable section
namespace Planar.ContinuousControls

open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations (strong realization physical variations
  realization_realize inclusion_dense target_sub_mem)
open ControlFoundations.ForcedEvolution (phase solution_restrict)
open ControlFoundations.ForcedReach (FreeEndpoint)
open ControlFoundations.WeakGluing (join join_solution join_terminal join_left join_right)
open Planar.Approximation (SignalsOn)
open Planar.Approximation.Periodic (Vorticity K M constant_value constant_mean Hypothesis)
open Planar.FiniteControls (total translate)
open Planar.TorusCriterion (lowerStrong lower_strong_realization)
open scoped ContDiff Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] {G : ι → C(Torus,Registry.Plane)}
  {a b ν T : ℝ} {x : L2} {f : ℝ → L2} {m : ℕ}

omit [Fintype ι] in
private theorem translated_signals {P : Type} [TopologicalSpace P] (T : ℝ)
    {c : P → ι → ℝ → ℝ} (hc : ∀ p, FiniteControls.Signals (b-a) (c p))
    (hj : ∀ i n, Continuous (fun z : P × ℝ => iteratedDeriv n (c z.1 i) z.2)) :
    SignalsOn T a b (fun p => translate a (c p)) := by
  refine ⟨fun p i => (hc p i).1.comp (contDiff_id.sub contDiff_const),?_,?_⟩
  · intro p i t ht
    have ht' : t-a ∈ tsupport (c p i) :=
      tsupport_comp_subset_preimage _ (continuous_id.sub continuous_const) ht
    obtain ⟨hl,hr⟩ := (hc p i).2.2 ht'
    exact ⟨by linarith,by linarith⟩
  · intro i n
    let F : C(P × Icc (0:ℝ) T,ℝ) :=
      ⟨fun z => iteratedDeriv n (c z.1 i) ((z.2:ℝ)-a),
        (hj i n).comp (continuous_fst.prodMk
          ((continuous_subtype_val.comp continuous_snd).sub continuous_const))⟩
    refine ⟨F.curry,fun p t => ?_⟩
    change iteratedDeriv n (c p i) ((t:ℝ)-a) = iteratedDeriv n (fun r => c p i (r-a)) t
    rw [iteratedDeriv_comp_sub_const]

/-- Keep the free solution until the common switching time. -/
private theorem join_free {u v : ℝ → L2} {c : ι → ℝ → ℝ}
    (ha : a ∈ Ioo 0 b) (hc : FiniteControls.Signals (b-a) c) (hu : Solution ν b x f u)
    (hv : Solution ν (b-a) (u a) (total (fun r => f (a+r)) G c) v) :
    Solution ν b x (total f G (translate a c)) (join a u v) ∧ join a u v b = v (b-a) := by
  have hd := sub_pos.mpr ha.2
  have h := join_solution ha.1 hd (solution_restrict hu ha.2.le) hv
  have he : join a f (total (fun r => f (a+r)) G c) = total f G (translate a c) := by
    funext t
    rcases le_or_gt t a with ht|ht
    · have hz (i : ι) : c i (t-a) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h' =>
          (sub_nonpos.mpr ht).not_gt ((hc i).2.2 h').1
      simp [join_left _ _ ht,total,translate,hz]
    · simp [join_right _ _ ht,total,translate]
  have ht := join_terminal a (b-a) hd u v
  rw [he,add_sub_cancel] at h
  rw [add_sub_cancel] at ht
  exact ⟨h,ht⟩

/-- A single smooth mean-free field suffices for the offset of the whole family. -/
private theorem smooth_offset {u : ℝ → L2} (hb : 0 < b) (hx : Velocity x)
    (hf : MemL2Hs 0 b f) (hr : ∀ᵐ t ∂volume.restrict (Icc 0 b), IsReal (f t))
    (hu : Solution ν b x f u) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : strong 1, ‖u b - toL2 (Momentum.constantField (M x f b)) - realization 1 d.val‖ < ε := by
  let v := AutonomousVorticityEvolution.constantField (period⁻¹ • M x f b)
  have he : physical v = toL2 (Momentum.constantField (M x f b)) := by
    rw [← realization_realize 1]
    exact constant_value 1 _
  have hv := hu.solenoidal b (right_mem_Icc.mpr hb.le)
  have hm : mean (u b) = mean (physical v) := by
    rw [he]
    exact (constant_mean _ hv (Planar.Periodic.energy_mean hb hx hf hr hu)).symm
  let y : variations := ⟨u b - physical v, target_sub_mem hv v
    (AutonomousVorticityInvariants.constantField_divergence _) hm⟩
  obtain ⟨_,⟨d,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp (inclusion_dense 1 y) ε hε
  change dist (u b - physical v) (realization 1 d.val) < ε at hd
  rw [he,dist_eq_norm] at hd
  exact ⟨d,hd⟩

/-- Translation of the short family to absolute time. This records the
controls themselves, jointly in the parameter and every time derivative. -/
theorem jump_family {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    {he : FreeEndpoint 1 ν b f} (hj : LastJump G 1 ν b f he)
    (T : ℝ) (hb : 0 < b) {u : ℝ → L2} (hu : Solution ν b x f u)
    (w : ℝ → phase 1) (hw : ContinuousOn w (Icc (b/2) b))
    (hwe : ∀ t ∈ Icc (b/2) b, realization 1 (w t).val = u t)
    (D : C(P,strong 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ Ioo 0 b, ∃ α : P → ι → ℝ → ℝ, SignalsOn T a b α ∧
      (∃ B : Set ℝ, IsCompact B ∧ B ⊆ Ioo a b ∧ ∀ p i, tsupport (α p i) ⊆ B) ∧ ∀ p, ∃ v,
      Solution ν b x (total f G (α p)) v ∧
        ‖v b - (u b + realization 1 (D p).val)‖ < ε := by
  let e := evolution P G 1 ν b f he
  let R : phase 1 →L[ℝ] L2 := (realization 1).comp (phase 1).subtypeL
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuous_iff.mp R.uniformContinuous ε hε
  obtain ⟨a,ha,U,hU,herr⟩ := Planar.Periodic.jump_at_endpoint e hb le_rfl w hw _
    (hj P (w b) D) δ hδ
  obtain ⟨_,c,hc,hcs,hjoint,hv⟩ := hU
  have ha' : a ∈ Ioo 0 b := ⟨(half_pos hb).trans ha.1,ha.2⟩
  refine ⟨a,ha',fun p => translate a (c p),translated_signals T hc hjoint,?_,fun p => ?_⟩
  · obtain ⟨B,hB,hsub,hs⟩ := hcs
    refine ⟨(fun t => t+a) '' B,hB.image (continuous_id.add continuous_const),?_,?_⟩
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨by linarith [(hsub ht).1],by linarith [(hsub ht).2]⟩
    · exact fun p i t h => ⟨t-a,hs p i
        (tsupport_comp_subset_preimage _ (continuous_id.sub continuous_const) h),sub_add_cancel _ _⟩
  obtain ⟨v,hs,hend⟩ := hv p
  change Solution ν (b-a) (realization 1 (w a).val) _ _ at hs
  rw [hwe a (Ioo_subset_Icc_self ha)] at hs
  obtain ⟨hs',he'⟩ := join_free ha' (hc p) hu hs
  refine ⟨_,hs',?_⟩
  rw [he',hend]
  have h := hclose (herr p)
  change dist (realization 1 (U p).val) (realization 1 ((w b).val + (D p).val)) < ε at h
  rw [dist_eq_norm,map_add,hwe b (right_mem_Icc.mpr (half_lt_self hb).le)] at h
  exact h

/-- The physical periodic estimate (3.5) with the prescribed spatial mean.
All vorticity orders at least one use the same order-one jump property.
Only the L² regularity of the prescribed force is used here. -/
theorem hypothesis_of_jumps (hm : 1 ≤ m) (hν : 0 < ν) (hx : Velocity x)
    (hf : MemL2Hs 0 T f) (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (hj : ∀ b ∈ Ioo 0 T, ∀ he : FreeEndpoint 1 ν b f, LastJump G 1 ν b f he) :
    Hypothesis G m ν T x f := by
  intro b hb γ hγ B hB
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB.1
  have hμ := Measure.restrict_mono_set (volume : Measure ℝ)
    (show Icc (0:ℝ) b ⊆ Icc 0 T from Icc_subset_Icc_right hb.2.le)
  have hf' : MemL2Hs 0 b f :=
    ⟨hf.1.mono_measure hμ,hf.2.1.filter_mono (ae_mono hμ),hf.2.2.mono_measure hμ⟩
  have hr' : ∀ᵐ t ∂volume.restrict (Icc 0 b), IsReal (f t) := hr.filter_mono (ae_mono hμ)
  obtain ⟨u,hu,⟨d⟩⟩ := Planar.Periodic.order_one_data hν hb.1 hx hf' hr'
  obtain ⟨w,hw,hwe⟩ := Planar.Periodic.order_one_continuous_phase d hν hf'
    (show b/2 ∈ Ioc 0 b from ⟨half_pos hb.1,(half_lt_self hb.1).le⟩)
  have hε := half_pos (div_pos hγ period_pos)
  obtain ⟨y,hy⟩ := smooth_offset hb.1 hx hf' hr' hu hε
  let D : C(B,strong 1) := ⟨fun z => lowerStrong hm (K m z.val) - y,
    ((lowerStrong hm).continuous.comp ((K m).continuous.comp continuous_subtype_val)).sub
      continuous_const⟩
  obtain ⟨a,ha,α,hα,_,hv⟩ := jump_family
    (hj b hb (Planar.Periodic.OrderOne.free_endpoint hν hf' hr')) T hb.1 hu w hw hwe D hε
  refine ⟨a,ha,α,hα,fun z => ?_⟩
  obtain ⟨v,hv',he⟩ := hv z
  refine ⟨v,hv',?_⟩
  change ‖v b - (u b + realization 1 ((lowerStrong hm (K m z.val)).val - y.val))‖ < _ at he
  rw [map_sub,lower_strong_realization] at he
  rw [ordinaryL2Norm,mul_comm]
  apply (lt_div_iff₀ period_pos).mp
  have herr := (norm_add_le _ _).trans_lt (add_lt_add he hy)
  rw [add_halves] at herr
  refine lt_of_eq_of_lt (congrArg Norm.norm ?_) herr
  abel

end Planar.ContinuousControls
