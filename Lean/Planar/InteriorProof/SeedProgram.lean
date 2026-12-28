module

public import Planar.InteriorProof.SeedUniversal
public import Planar.InteriorProof.SeedFree

/-! # Finite programs with free intervals and jumps -/
@[expose] public noncomputable section
namespace Planar.Interior.Seed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
set_option maxHeartbeats 1600000

variable {K : Type} [MetricSpace K] {E : Submodule ℝ (X Ω)} {y : X Ω} {b s : ℝ}
    {U V W : C(K,X Ω)}

/-- Programs on a common physical clock with a fixed body force.
The space E specifies the allowed instantaneous directions. -/
inductive Program (ν : ℝ) (F : ℝ → H Ω) (E : Submodule ℝ (X Ω)) :
    ℝ → C(K,X Ω) → ℝ → C(K,X Ω) → Prop
| refl (b : ℝ) (U : C(K,X Ω)) : Program ν F E b U b U
| jump {b s : ℝ} {U V : C(K,X Ω)} (p : Program ν F E b U s V) {z : X Ω} (hz : z ∈ E) (A : C(K,ℝ)) :
    Program ν F E b U s (V + A • ContinuousMap.const K z)
| free {b s t : ℝ} {U V W : C(K,X Ω)} (p : Program ν F E b U s V) (hst : s < t)
    (ha : ∀ k, Advance ν F s t (V k) (W k)) : Program ν F E b U t W

theorem Program.le (p : Program ν F E b U T V) : b ≤ T := by
  induction p with
  | refl => exact le_rfl
  | jump _ _ _ ih => exact ih
  | free _ h _ ih => exact ih.trans h.le

theorem Program.trans (p : Program ν F E b U s V) (q : Program ν F E s V T W) :
    Program ν F E b U T W := by
  induction q with
  | refl => exact p
  | jump _ hz A ih => exact (ih p).jump hz A
  | free _ h ha ih => exact (ih p).free h ha

variable [CompactSpace K] {w : X Ω}

/-- Realization of any fixed finite program in the uniform closure of
the single-input physical endpoint families. -/
theorem Program.realize (dom : Domain Ω Γ) (hν : 0 < ν) (hb : 0 < b)
    (hf : MemLp F 2 τ) (hu : U ∈ closure (family K ν b y F w))
    (p : Program ν F (universal w) b U T V) : V ∈ closure (family K ν T y F w) := by
  induction p with
  | refl => exact hu
  | jump p hz A ih =>
    exact universal_le hν (hb.trans_le p.le) y hf hz _ (ih hf hu) A
  | free p h ha ih =>
    exact advance_closure dom hν (hb.trans_le p.le) h hf
      (ih (hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right h.le))) hu) ha


/-- The terminal controls vanish on a common final interval. The
incoming states form a compact set, even as the launch time varies. -/
theorem earlier (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (hu : U ∈ family K ν T y F w) :
    ∃ J : Set (X Ω), IsCompact J ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ b : ℝ in 𝓝[<] T, ∃ V ∈ family K ν b y F w, range V ⊆ J ∧ dist V U < ε := by
  obtain ⟨α,ha,hu⟩ := hu
  choose u hval using hu
  let q (k : K) := Classical.choice
    (dom.strong_evolution hν T hT y _ (load_mem (ha.pulses k) hf _) (u k))
  let I := Icc (0:ℝ) T
  let Z (p : I × K) := reconstruction dom.curl_bijective ((q p.2).z p.1)
  have hc : Continuous Z :=
    (reconstruction dom.curl_bijective).continuous.comp (continuous_paths dom hν hT hf ha q)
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
  have ha' : Coeff b α := ⟨fun k => ⟨(ha.pulses k).smooth,(ha.pulses k).compact,
    (hsub k).trans hJb⟩,ha.derivatives,J,hJ,hJb,hsub⟩
  refine ⟨W r,⟨_,ha',?_⟩,?_,by rw [← he]; exact hball (x := r) hbδ⟩
  · intro k
    obtain ⟨v,hv,_⟩ := (u k).restrict_time hbt.le
    exact ⟨v,((q k).recover dom b r.property).trans (congrFun hv b).symm⟩
  · rintro _ ⟨k,rfl⟩
    exact ⟨(r,k),rfl⟩

end Planar.Interior.Seed
