module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FixedMean.Curls
public import Planar.FixedMean.Clock
public import Planar.ContinuousControls.Hypothesis

/-! # Terminal approximation in the prescribed mean class

Use the very same availability space for every switch time. The freely
evolved velocity need only be of order one at positive times. The
difference between it and the requested terminal family lies in the
fluctuation space, even if neither is smooth.
-/
@[expose] public noncomputable section
namespace Planar.FixedMean
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open PhysicalObservations (realization)
open ForcedEvolution (phase solution_restrict)
open ControlFoundations.WeakGluing (join join_solution join_terminal join_left join_right)
open Approximation (SignalsOn)
open Approximation.Periodic (M)
open FiniteControls (total)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 650000

variable {ι : Type} [Fintype ι] {G : ι → C(Torus,Registry.Plane)}
  {ν T a b : ℝ} {f : ℝ → L2} {x : L2} {K : Type} [MetricSpace K] [CompactSpace K]

private theorem prefix_join {α : ι → ℝ → ℝ} {u v : ℝ → L2}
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

variable (D : Data G ν T f)

omit [Fintype ι] in
include D in
theorem Data.free_mean (hx : Velocity x) {u : ℝ → L2} (hu : Solution ν T x f u)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (w : Phase) (hw : realization 1 w.val = u t) :
    average w = M x f t := by
  have hμ := Measure.restrict_mono_set (volume : Measure ℝ)
    (show Icc (0:ℝ) t ⊆ Icc 0 T from Icc_subset_Icc_right ht.2)
  have hf : MemL2Hs 0 t f :=
    ⟨D.force.1.mono_measure hμ,D.force.2.1.filter_mono (ae_mono hμ),
      D.force.2.2.mono_measure hμ⟩
  apply (restore_iff x f t w).mp
  apply restore_of_mean
  rw [hw]
  exact Periodic.energy_mean ht.1 hx hf (D.real.filter_mono (ae_mono hμ))
    (solution_restrict hu ht.2)

/-- Uniform approximation of any continuous order-one family with
the prescribed mean. Both the incoming and terminal velocities are
in the original phase. The controls are on the original time axis. -/
theorem Data.terminal (hx : Velocity x) (ha : D.available x = zeroPhase)
    (hb : b ∈ Ioc 0 T) (z : C(K,Phase)) (hz : ∀ p, average (z p) = M x f b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ Ioo 0 b, ∃ α : K → ι → ℝ → ℝ, SignalsOn T a b α ∧
      (∃ B : Set ℝ, IsCompact B ∧ B ⊆ Ioo a b ∧ ∀ p i, tsupport (α p i) ⊆ B) ∧
      ∃ y : C(K,Phase), (∀ p, average (y p) = M x f b) ∧
        (∀ p, ∃ v, Solution ν b x (total f G (α p)) v ∧ v b = realization 1 (y p).val) ∧
        dist y z < ε := by
  obtain ⟨u,hu,⟨d⟩⟩ := Periodic.order_one_data D.visc D.time hx D.force D.real
  obtain ⟨w,hw,hwe⟩ := Periodic.order_one_continuous_phase d D.visc D.force
    (show b/2 ∈ Ioc 0 T from ⟨half_pos hb.1,(half_lt_self hb.1).le.trans hb.2⟩)
  have hm (t : ℝ) (ht : t ∈ Icc (b/2) b) : average (w t) = M x f t :=
    D.free_mean hx hu ⟨(half_pos hb.1).trans_le ht.1,ht.2.trans hb.2⟩ _
      (hwe t ⟨ht.1,ht.2.trans hb.2⟩)
  let v := ContinuousMap.const K (w b)
  have hmem (p : K) : (z - v) p ∈ D.available x := by
    rw [ha,mem_zeroPhase,erase_eq_self_iff]
    change average (z p - w b) = 0
    rw [average.map_sub,hz,hm b (right_mem_Icc.mpr (half_lt_self hb.1).le),sub_self]
  have h := (D.shift_iff x _).mp (D.family_shift x (z - v) hmem) v
  rw [add_sub_cancel] at h
  obtain ⟨a,ha',y,hy,he⟩ := Periodic.jump_at_endpoint (D.auxiliary x K) hb.1 hb.2 w
    (hw.mono (Icc_subset_Icc_right hb.2)) z h ε hε
  have h₀ := (half_pos hb.1).trans ha'.1
  have hr := (D.exact_reach x K h₀.le hb.2 (ContinuousMap.const K (w a)) y (fun _ => hm a (Ioo_subset_Icc_self ha'))).mp hy
  obtain ⟨α,hα,⟨B,hB,hsub,hs⟩,hsol⟩ := absolute_signals T hr
  refine ⟨a,⟨h₀,ha'.2⟩,α,hα,⟨B,hB,hsub,hs⟩,y,?_,?_,(ContinuousMap.dist_lt_iff hε).mpr he⟩
  · intro p
    apply (restore_iff _ _ _ _).mp
    exact preserve D.force D.real D.zero h₀.le hb.2 (u := fun _ => w a) (v := y) hr
      (fun _ => (restore_iff _ _ _ _).mpr (hm a (Ioo_subset_Icc_self ha'))) p
  · intro p
    obtain ⟨j,hj,hje⟩ := hsol p
    change Solution ν (b-a) (realization 1 (w a).val) _ _ at hj
    rw [hwe a ⟨ha'.1.le,ha'.2.le.trans hb.2⟩] at hj
    obtain ⟨h₁,h₂⟩ := prefix_join h₀ ha'.2 hb.2 hu (fun i => (hs p i).trans hsub) hj
    exact ⟨_,h₁,h₂.trans hje⟩

end Planar.FixedMean
