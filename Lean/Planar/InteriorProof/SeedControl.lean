module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.SeedRestart

/-! # Interior control from stability under admissible returns -/
@[expose] public noncomputable section
namespace Planar.Interior.Seed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
set_option maxHeartbeats 1600000

variable {w : X Ω}

def Stability (R : Returns.Rule (X Ω)) (w : X Ω) : Prop :=
  ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ y : X Ω, ∀ F : ℝ → H Ω,
    MemLp F 2 (volume.restrict (Icc 0 T)) →
    ∀ (K : Type) [MetricSpace K] [CompactSpace K],
      Returns.Stable R (directions (family K ν T y F w))

/-- The actual profile belongs to the direction space. Stability of
that space would therefore give every generated direction without
another assumption about the seed. -/
theorem generated_le {K : Type} [MetricSpace K] [CompactSpace K]
    (dom : Domain Ω Γ) (hw : curl Ω w ∈ TestSpace Ω)
    (R : Returns.Rule (X Ω)) (hstab : Stability R w)
    (hν : 0 < ν) (hT : 0 < T) (y : X Ω) (hf : MemLp F 2 τ) :
    Returns.generated R {w} ≤ directions (family K ν T y F w) :=
  Returns.minimal (directions_closed _) (singleton_subset_iff.mpr
    (available dom hν hT hf hw y)) (hstab ν T hν hT y F hf K)

/-- The final compact-family argument also works for subsets of the
physically attained endpoints. It does not require uniqueness of
arbitrary weak-solution witnesses. -/
theorem write_subset (dom : Domain Ω Γ) (c : Chart Ω Γ)
    (W : H Ω) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (P : X Ω →L[ℝ] E)
    (h : ∀ (K : Type) [MetricSpace K] [CompactSpace K],
       ∃ D : Set C(K,X Ω), D.Nonempty ∧ D ⊆ families K c ν T x F W ∧
       ∀ z : X Ω, circulation z = 0 → z ∈ directions D) :
    WriteAt c ν T x F W P := by
  intro s R r _ η hη
  let K := ↥(closedBall (0 : P.range) r)
  obtain ⟨D,hn,hsub,hdir⟩ := h K
  let Y : C(K,Solenoidal Ω) := ⟨fun p => energy Ω (s + R p),
    (energy Ω).continuous.comp
      (continuous_const.add (R.continuous.comp continuous_subtype_val))⟩
  obtain ⟨U,hclose⟩ := (dense_families dom D hn hdir).exists_dist_lt Y hη
  let J := ContinuousLinearMap.compLeftContinuous ℝ K (energy Ω)
  have hu : dist (J U.val) Y < η := by rw [dist_comm]; exact hclose
  refine ⟨J U.val,?_,?_⟩
  · intro p
    obtain ⟨α,_,_,_,_,ha⟩ := hsub U.property
    exact ⟨U.val p,⟨α p,(ha p).1,(ha p).2.2⟩,rfl⟩
  · intro p
    have he := (ContinuousMap.dist_lt_iff hη).mp hu p
    rw [dist_eq_norm] at he
    exact he

/-- After the jump of the physical profile, the remaining requirements
are the stable return action and the classification of annihilators. -/
theorem of_stable_directions (dom : Domain Ω Γ) (c : Chart Ω Γ)
    (hcirc : circulation w = 0) (hw : curl Ω w ∈ TestSpace Ω)
    (ht : ∀ o, diskAt Ω o → moment o w ≠ 0)
    (R : Returns.Rule (X Ω)) (hm : MomentForm (Returns.generated R {w}))
    (hstab : Stability R w) : Controls c (val Ω w) := by
  have hi := Returns.contains R ({w} : Set (X Ω))
  have hgen := eliminate_moment _ (Returns.closed R {w}) hm
    (fun o ho => ⟨w,hi (mem_singleton w),hcirc,ht o ho⟩)
  intro ν T hν hT u₀ hx F hf k P v ε hε
  have hwrite : ∀ b ∈ Ioo (T/2) T, WriteAt c ν b u₀ F (val Ω w) P := by
    intro b hb
    have hb₀ := (half_pos hT).trans hb.1
    have hfb := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hb.2.le))
    obtain ⟨y,hy⟩ := restart dom hν hb₀ c hx hfb hw
    have hd := half_pos hb₀
    have hg := Free.shift_force hfb hd.le (half_lt_self hb₀).le
    refine write_subset dom c _ P ?_
    intro K _ _
    obtain ⟨hn,hsub,_⟩ := hy K
    exact ⟨_,hn,hsub,fun z hz => generated_le dom hw R hstab hν hd y hg (hgen z hz)⟩
  obtain ⟨z,⟨α,hα,hz⟩,he,hp⟩ := terminal dom hν hT hf P hwrite v ε hε
  exact ⟨α,hα,z,hz,he,hp⟩

/-- For (2.1) all seed data, including the test-curl property and disk
moment, follow from localization in the control region. -/
theorem profile (dom : Domain Ω Γ) (c : Chart Ω Γ)
    {ω : Set Plane} (hsub : ω ⊆ Ω) {z : Plane} {a : ℝ} (ha : 0 < a)
    (hω : ∀ x, Profile.sq (x-z) < (3*a)^2 → x ∈ ω)
    (hw : ⇑(val Ω w) =ᵐ[volume.restrict Ω] Profile.W a z)
    (R : Returns.Rule (X Ω)) (hm : MomentForm (Returns.generated R {w}))
    (hstab : Stability R w) : Controls c (val Ω w) := by
  obtain ⟨v,hv,hcirc⟩ := Profile.jet dom hsub ha hω
  rw [val_injective dom.isOpen (Lp.ext (hv.trans hw.symm))] at hcirc
  have hloc := (Profile.localized ha hω).trans hsub
  have htest := curl_test_mem dom (Profile.smooth ha z) (Profile.compact ha z)
    hloc (Profile.solenoidal ha z) hw
  exact of_stable_directions dom c hcirc htest
    (fun o _ => (profile_moment_neg dom ha hloc hw o).ne) R hm hstab

end Planar.Interior.Seed
