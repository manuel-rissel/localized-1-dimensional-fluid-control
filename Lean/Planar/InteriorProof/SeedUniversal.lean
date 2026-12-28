module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.SeedControl

/-! # The common direction space and the closure of the available increments -/
@[expose] public noncomputable section
namespace Planar.Interior.Seed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
set_option maxHeartbeats 1600000

variable {w : X Ω}

/-- Common directions for all strong restarts. Each individual membership
permits a different sequence of smooth realizing controls. -/
def universal (w : X Ω) : Submodule ℝ (X Ω) where
  carrier := {v | ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ y : X Ω, ∀ F : ℝ → H Ω,
    MemLp F 2 (volume.restrict (Icc 0 T)) →
    ∀ (K : Type) [MetricSpace K] [CompactSpace K], v ∈ directions (family K ν T y F w)}
  zero_mem' := fun _ _ _ _ _ _ _ _ _ _ => Submodule.zero_mem _
  add_mem' := fun hx hy ν T hν hT y F hf K _ _ =>
    Submodule.add_mem _ (hx ν T hν hT y F hf K) (hy ν T hν hT y F hf K)
  smul_mem' := fun r _ hv ν T hν hT y F hf K _ _ =>
    Submodule.smul_mem _ r (hv ν T hν hT y F hf K)

theorem universal_le {K : Type} [MetricSpace K] [CompactSpace K]
    (hν : 0 < ν) (hT : 0 < T) (y : X Ω) (hf : MemLp F 2 τ) :
    universal w ≤ directions (family K ν T y F w) :=
  fun _ h => h ν T hν hT y F hf K

theorem universal_closed (w : X Ω) : IsClosed (universal w : Set (X Ω)) := by
  apply isClosed_of_closure_subset
  intro z hz ν T hν hT y F hf K _ _
  exact closure_minimal (s := (universal w : Set (X Ω)))
    (t := (directions (family K ν T y F w) : Set (X Ω)))
    (fun _ h => universal_le hν hT y hf h) (directions_closed _) hz

theorem universal_mem (dom : Domain Ω Γ) (hw : curl Ω w ∈ TestSpace Ω) :
    w ∈ universal w := fun _ _ hν hT y _ hf _ _ _ => available dom hν hT hf hw y

/-- The circulation-free directions with compact, smooth vorticity. -/
def core (dom : Domain Ω Γ) (w : X Ω) : Submodule ℝ (X Ω) where
  carrier := {v | v ∈ universal w ∧ curl Ω v ∈ TestSpace Ω ∧ circulation v = 0}
  zero_mem' := ⟨(universal w).zero_mem,by simp,by rw [circulation,map_zero,integral_congr_ae (Lp.coeFn_zero _ _ _)]; simp⟩
  add_mem' := by
    rintro x y ⟨hx,tx,cx⟩ ⟨hy,ty,cy⟩
    refine ⟨(universal w).add_mem hx hy, by rw [map_add]; exact Submodule.add_mem _ tx ty,?_⟩
    let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr
      ((measure_mono subset_closure).trans_lt dom.bounded.isCompact_closure.measure_lt_top).ne
    unfold circulation at *
    rw [map_add,integral_congr_ae (Lp.coeFn_add (curl Ω x) (curl Ω y)),integral_add'
      ((Lp.memLp _).integrable (by norm_num)) ((Lp.memLp _).integrable (by norm_num)),cx,cy,add_zero]
  smul_mem' := by
    rintro r x ⟨hx,tx,cx⟩
    refine ⟨(universal w).smul_mem _ hx, by rw [map_smul]; exact Submodule.smul_mem _ _ tx,?_⟩
    unfold circulation at *
    rw [map_smul,integral_congr_ae (Lp.coeFn_smul r (curl Ω x))]; simp only [Pi.smul_apply,integral_smul,cx,smul_zero]


/-- The closure taken before applying the minimality argument. -/
def space (dom : Domain Ω Γ) (w : X Ω) := (core dom w).topologicalClosure

theorem space_le (dom : Domain Ω Γ) (w : X Ω) : space dom w ≤ universal w :=
  fun _ hv => closure_minimal (s := (core dom w : Set (X Ω)))
    (fun _ h => h.1) (universal_closed w) hv

theorem seed_mem (dom : Domain Ω Γ) (hw : curl Ω w ∈ TestSpace Ω)
    (hcirc : circulation w = 0) : w ∈ space dom w :=
  (core dom w).le_topologicalClosure ⟨universal_mem dom hw,hw,hcirc⟩

/-- Passing the return property from compactly supported smooth curls to
their closure uses only continuity of the homogeneous linearized map. -/
theorem stable_of_core (dom : Domain Ω Γ) (R : Returns.Rule (X Ω))
    (h : ∀ a b f U, R a b f U → a ∈ space dom w → b ∈ space dom w → f ∈ space dom w →
      ∀ z ∈ core dom w, U z ∈ core dom w) :
    Returns.Stable R (space dom w) := by
  intro a b f U hr ha hb hf z hz
  exact closure_minimal (s := (core dom w : Set (X Ω))) (t := U ⁻¹' closure (core dom w : Set (X Ω)))
    (fun v hv => subset_closure (h a b f U hr ha hb hf v hv))
    (isClosed_closure.preimage U.continuous) hz

/-- A single stable space works for all actual compact families. -/
theorem of_universal (dom : Domain Ω Γ) (c : Chart Ω Γ)
    (hw : curl Ω w ∈ TestSpace Ω)
    (hgen : ∀ z : X Ω, circulation z = 0 → z ∈ universal w) :
    Controls c (val Ω w) := by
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
    exact ⟨_,hn,hsub,fun z hz => universal_le hν hd y hg (hgen z hz)⟩
  obtain ⟨z,⟨α,hα,hz⟩,he,hp⟩ := terminal dom hν hT hf P hwrite v ε hε
  exact ⟨α,hα,z,hz,he,hp⟩

/-- The profile-specific reduction to one common return property and
the wall classification of annihilators. -/
theorem profile_universal (dom : Domain Ω Γ) (c : Chart Ω Γ)
    {ω : Set Plane} (hsub : ω ⊆ Ω) {z : Plane} {a : ℝ} (ha : 0 < a)
    (hω : ∀ x, Profile.sq (x-z) < (3*a)^2 → x ∈ ω)
    (hw : ⇑(val Ω w) =ᵐ[volume.restrict Ω] Profile.W a z)
    (R : Returns.Rule (X Ω)) (hm : MomentForm (Returns.generated R {w}))
    (hstab : Returns.Stable R (space dom w)) : Controls c (val Ω w) := by
  obtain ⟨v,hv,hcirc⟩ := Profile.jet dom hsub ha hω
  rw [val_injective dom.isOpen (Lp.ext (hv.trans hw.symm))] at hcirc
  have hloc := (Profile.localized ha hω).trans hsub
  have htest := curl_test_mem dom (Profile.smooth ha z) (Profile.compact ha z)
    hloc (Profile.solenoidal ha z) hw
  have hi := Returns.contains R ({w} : Set (X Ω))
  have hgen := eliminate_moment _ (Returns.closed R {w}) hm
    (fun o _ => ⟨w,hi (mem_singleton w),hcirc,(profile_moment_neg dom ha hloc hw o).ne⟩)
  have hle : Returns.generated R {w} ≤ space dom w :=
    Returns.minimal (core dom w).isClosed_topologicalClosure
      (singleton_subset_iff.mpr (seed_mem dom htest hcirc)) hstab
  exact of_universal dom c htest fun z hz => space_le dom w (hle (hgen z hz))

end Planar.Interior.Seed
