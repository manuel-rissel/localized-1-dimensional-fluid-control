module

public import Planar.Multiple.Family

/-! # Free advancement and early launch for a compact family -/

@[expose] public noncomputable section
namespace Planar.Interior.Multiple
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : C(K,X Ω)} {α : K → ι → ℝ → ℝ}
set_option maxHeartbeats 1500000

open Seed (Advance continuous_advance)

variable {b : ℝ}

theorem change_drive {G : ℝ → H Ω} (he : EqOn F G (Icc 0 T))
    (a : EnergyVelocity Ω ν T x F) :
    ∃ b : EnergyVelocity Ω ν T x G, b.U = a.U := by
  refine ⟨{a with equation := ?_},rfl⟩
  intro K l t ht v
  rw [a.equation l t ht v]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht.1] at hr
  dsimp only
  rw [velocityRHS_apply,velocityRHS_apply,he (Icc_subset_Icc_right ht.2 hr)]

theorem advance_actual (dom : Domain Ω Γ) (hν : 0 < ν)
    (hb : 0 < b) (hbt : b < T) (hf : MemLp F 2 τ) {U : C(K,X Ω)}
    (hu : U ∈ family K ν b y F w) :
    ∃ V ∈ family K ν T y F w, ∀ k, Advance ν F b T (U k) (V k) := by
  obtain ⟨α,ha,hu⟩ := hu
  obtain ⟨J,hJ,hs,hj⟩ := ha.common
  have ha' : Packet T α := ha.shrink hJ (hs.trans (Ioo_subset_Ioo le_rfl hbt.le)) hj
  obtain ⟨V,hV⟩ := solve dom hν (hb.trans hbt) hf y w ha'
  refine ⟨V,⟨_,ha',hV⟩,?_⟩
  intro k
  obtain ⟨u,hu⟩ := hu k
  obtain ⟨v,hv⟩ := hV k
  have hg := drive_mem (ha.pulses k) hf w
  obtain ⟨v',hv',_⟩ := v.restrict_time hbt.le
  have hgb := hg.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hbt.le))
  have he : val Ω (U k) = v.U b := hu.trans (((u.unique v' dom hν hgb).1
    (show b ∈ Icc (0:ℝ) b from ⟨hb.le,le_rfl⟩)).trans (congrFun hv' b))
  unfold Advance
  rw [he]
  obtain ⟨a,ha₀,_⟩ := v.restart dom hg (show b ∈ Icc (0:ℝ) T from ⟨hb.le,hbt.le⟩)
  have ht : EqOn (fun t => drive F w (α k) (b+t)) (fun t => F (b+t)) (Icc 0 (T-b)) := by
    intro t h
    exact tail (ha.pulses k) F _ (show b+t ∈ Icc b T from ⟨le_add_of_nonneg_right h.1,
      by linarith [h.2]⟩)
  obtain ⟨r,hr⟩ := change_drive ht a
  refine ⟨r,?_⟩
  simp only [hr,ha₀,add_sub_cancel,hv]

theorem advance_closure [CompactSpace K] (dom : Domain Ω Γ) (hν : 0 < ν)
    (hb : 0 < b) (hbt : b < T) (hf : MemLp F 2 τ) {U V : C(K,X Ω)}
    (hu : U ∈ closure (family K ν b y F w))
    (ha : ∀ k, Advance ν F b T (U k) (V k)) :
    V ∈ closure (family K ν T y F w) := by
  obtain ⟨S,hS⟩ := continuous_advance dom hν hb hbt hf
  have hcont : Continuous (fun u : C(K,X Ω) => S.comp u) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact S.continuous.comp (by exact continuous_eval)
  have hv : S.comp U = V := ContinuousMap.ext fun k => (hS _ _).mp (ha k)
  rw [← hv]
  refine closure_minimal (s := family K ν b y F w)
    (t := (fun u : C(K,X Ω) => S.comp u) ⁻¹' closure (family K ν T y F w))
    ?_ (isClosed_closure.preimage hcont) hu
  intro u h
  obtain ⟨v,hv,hg⟩ := advance_actual dom hν hb hbt hf h
  have he : S.comp u = v := ContinuousMap.ext fun k => (hS _ _).mp (hg k)
  change S.comp u ∈ closure (family K ν T y F w)
  rw [he]
  exact subset_closure hv

variable [CompactSpace K] {U : C(K,X Ω)}

/-- The terminal controls vanish on a common final interval. The
incoming states form a compact set, even as the launch time varies. -/
theorem earlier (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (hu : U ∈ family K ν T y F w) :
    ∃ J : Set (X Ω), IsCompact J ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ b : ℝ in 𝓝[<] T, ∃ V ∈ family K ν b y F w, range V ⊆ J ∧ dist V U < ε := by
  obtain ⟨α,ha,hu⟩ := hu
  choose u hval using hu
  let q (k : K) := Classical.choice
    (dom.strong_evolution hν T hT (y k) _ (drive_mem (ha.pulses k) hf _) (u k))
  let I := Icc (0:ℝ) T
  let Z (p : I × K) := reconstruction dom.curl_bijective ((q p.2).z p.1)
  have hc : Continuous Z :=
    (reconstruction dom.curl_bijective).continuous.comp (continuous_paths dom hν hf ha q)
  let W (t : I) : C(K,X Ω) := ⟨fun k => Z (t,k),hc.comp (continuous_const.prodMk continuous_id)⟩
  have hW : Continuous W := ContinuousMap.continuous_of_continuous_uncurry W hc
  let t : I := ⟨T,hT.le,le_rfl⟩
  have he : W t = U := ContinuousMap.ext fun k =>
    val_injective dom.isOpen (((q k).recover dom T t.property).trans (hval k).symm)
  obtain ⟨J,hJ,hJ',hsub⟩ := ha.common
  have hJ₀ : ∃ d, d < T ∧ ∀ t ∈ J, t ≤ d := by
    rcases J.eq_empty_or_nonempty with h|h
    · exact ⟨0,hT,by simp [h]⟩
    · obtain ⟨d,hd,hmax⟩ := hJ.exists_isGreatest h
      exact ⟨d,(hJ' hd).2,fun _ h => hmax h⟩
  obtain ⟨d,hd,hmax⟩ := hJ₀
  refine ⟨range Z,isCompact_range hc,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,hball⟩ := Metric.continuousAt_iff.mp (hW.continuousAt (x := t)) ε hε
  filter_upwards [(eventually_gt_nhds hd).filter_mono nhdsWithin_le_nhds,
    (eventually_gt_nhds hT).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds T hδ)] with b hdb hb hbt hbδ
  change b < T at hbt
  let r : I := ⟨b,hb.le,hbt.le⟩
  have hJb : J ⊆ Ioo 0 b := fun a h => ⟨(hJ' h).1,(hmax a h).trans_lt hdb⟩
  have ha' : Packet b α := ha.shrink hJ hJb hsub
  refine ⟨W r,⟨_,ha',?_⟩,?_,by rw [← he]; exact hball (x := r) hbδ⟩
  · intro k
    obtain ⟨v,hv,_⟩ := (u k).restrict_time hbt.le
    exact ⟨v,((q k).recover dom b r.property).trans (congrFun hv b).symm⟩
  · rintro _ ⟨k,rfl⟩
    exact ⟨(r,k),rfl⟩

end Planar.Interior.Multiple
