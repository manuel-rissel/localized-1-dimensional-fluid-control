module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FixedWall.Return
public import Planar.AngularExample.Generated

/-!
# The angular obstruction with the original body force

Both jumps in the disk construction can be made using only translations
on prefixes of the chosen interval. The intermediate free evolution uses
the given viscosity and force. Hence the moment criterion suffices for
density on every subinterval of the original physical clock.
-/

@[expose] public noncomputable section
namespace Planar.Interior.FixedWall
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
open Multiple (Windows family drive Packet)
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {z : X Ω}
set_option maxHeartbeats 1500000

open WallEvolution (state LocallySaturating)
open Passage (Data)
open Multiple (earlier)
open DiskControl

variable [CompactSpace K] {y : C(K,X Ω)} {E : Submodule ℝ (X Ω)}
  {U V : Data Ω} {dom : Domain Ω Γ} {L : Solenoidal Ω →L[ℝ] ℝ}
  {δ : ℝ} {X₀ : C(K,X Ω)}

/-- The first jump puts every incoming state on the circular reference
motion. After free evolution, the second jump removes the reference
motion while preserving the error. Both jumps are energy limits. -/
private theorem two_jumps (h : Pair dom E L U V)
    (hpref : ∀ d : ℝ, 0 < d → d ≤ T → E ≤ directions (family K ν d y F w)) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (hx : X₀ ∈ family K ν T y F w)
    (hmild : ∀ a : ℝ, |a| < δ → mild ν a U) (A : C(K,ℝ)) (ha : ‖A‖ < δ) :
    project K Ω X₀ + A • ContinuousMap.const K (energy Ω (state dom V)) ∈
      reached (family K ν T y F w) := by
  let D := family K ν T y F w
  let J := project K Ω
  let z := energy Ω (state dom V)
  let H := A • ContinuousMap.const K z
  have ha' (k : K) : |A k| < δ := by
    rw [← Real.norm_eq_abs]
    exact (A.norm_coe_le_norm k).trans_lt ha
  obtain ⟨I,hI,he⟩ := earlier dom hν hT hf hx
  obtain ⟨m,hm⟩ := hI.exists_bound_of_continuousOn
    (L.continuous.comp (energy Ω).continuous).continuousOn
  rw [← (closed D).closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have he' := half_pos hε
  obtain ⟨η,hη,hj⟩ := Metric.continuousAt_iff.mp (J.continuous.continuousAt (x := X₀)) (ε/2) he'
  have hb₀ : ∀ᶠ b in 𝓝[<] T, 0 < b ∧ b < T :=
    ((eventually_gt_nhds hT).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨b,⟨hb,hbt⟩,⟨B,hB,hbi,hbx⟩,ht⟩ :=
    (hb₀.and ((he η hη).and (tracking h hν hT hf m δ _ he'))).exists
  let M := L.compLeftContinuous ℝ K (J B)
  let P := launch dom U V ν (T-b) A M
  let Q := launch dom U V ν (T-b) A (M+A)
  have hp : J P ∈ reached (family K ν b y F w) :=
    h.coord.same (hpref b hb hbt.le) (actual hB)
      (fun k => launch_eq h _ _ _ M k)
  obtain ⟨R,hR,hr⟩ := coast dom hν hb hbt hf hp
  have hclose : dist (J R) (J Q) < ε/2 := by
    apply (ContinuousMap.dist_lt_iff he').mpr
    intro k
    have hmk : |M k| ≤ m := by
      rw [← Real.norm_eq_abs]
      exact hm _ (hbi (mem_range_self k))
    exact ht _ _ hmk (ha' k) (hmild _ (ha' k)) _ (hr k)
  have hs : J B + H + (J R - J Q) ∈ reached D := by
    apply h.coord.same (hpref T hT le_rfl) (lift hR)
    intro k
    change L (energy Ω (B k) + A k • energy Ω (state dom V) +
      (energy Ω (R k) - energy Ω (launch dom U V ν (T-b) A (M+A) k))) = _
    rw [map_add,map_add,map_smul,map_sub,h.coord.unit,smul_eq_mul,mul_one,launch_eq h,
      ContinuousMap.add_apply]
    change M k + A k + (L (energy Ω (R k)) - (M k + A k)) = _
    rw [add_sub_cancel]
    rfl
  refine ⟨_,hs,?_⟩
  change dist (J X₀ + H) (J B + H + (J R - J Q)) < ε
  rw [dist_comm]
  apply (ContinuousMap.dist_lt_iff hε).mpr
  intro k
  have hq := (ContinuousMap.dist_lt_iff he').mp hclose k
  have hj' := (ContinuousMap.dist_lt_iff he').mp (hj hbx) k
  change dist (J B k + H k + (J R k - J Q k)) (J X₀ k + H k) < ε
  refine (dist_triangle _ (J B k + H k) _).trans_lt ?_
  rw [dist_add_right,dist_eq_norm,add_sub_cancel_left,← dist_eq_norm]
  exact (add_lt_add hq hj').trans_eq (add_halves ε)

private theorem energy_full (h : Pair dom E L U V) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (y : C(K,X Ω))
    (hpref : ∀ d : ℝ, 0 < d → d ≤ T → E ≤ directions (family K ν d y F w))
    (Y : C(K,Solenoidal Ω)) :
    Y ∈ reached (family K ν T y F w) := by
  obtain ⟨δ,hδ,hmild⟩ := mild_small ν U
  exact h.coord.full_of_small (hpref T hT le_rfl)
    (Multiple.nonempty dom hν hT hf y w) hδ
    (fun _ hx => two_jumps h hpref hν hT hf hx hmild) Y

/-- The moment criterion only needs translations for the prefixes of
the physical experiment under consideration. -/
theorem dense_of_moments (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (y : C(K,X Ω)) (hc : IsClosed (E : Set (X Ω)))
    (hm : MomentForm E)
    (hpref : ∀ d : ℝ, 0 < d → d ≤ T → E ≤ directions (family K ν d y F w)) :
    Dense (family K ν T y F w) := by
  apply strong dom hν hT hf
  intro b hb Y
  have hg := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hb.2.le))
  by_cases hn : DiskControl.space E = ⊤
  · exact full (hpref b hb.1 hb.2.le) (Multiple.nonempty dom hν hb.1 hg y w) hn _
  have ho : ∃ o, diskAt Ω o := by
    by_contra h
    exact hn (Submodule.dense_iff_topologicalClosure_eq_top.mp
      (energy_dense dom E (eliminate_moment _ hc hm (fun o ho => (h ⟨o,ho⟩).elim))))
  obtain ⟨o,ho⟩ := ho
  obtain ⟨L,U,V,h⟩ := pair dom ho hm hc hn
  exact energy_full h hν hb.1 hg y (fun t ht ht' => hpref t ht (ht'.trans hb.2.le)) _

theorem family_dense (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hm : MomentForm (translations ν T F w))
    {l d : ℝ} (hl : 0 ≤ l) (hd : 0 < d) (ht : l+d ≤ T) (y : C(K,X Ω)) :
    Dense (family K ν d y (fun t => F (l+t)) w) :=
  dense_of_moments dom hν hd (shift hl hd.le ht hf) y (translations_closed ν T F w) hm
    (fun _ hs hsd => translations_le hl hs (by linarith) y)

/-- The fixed-data analogue of the density conclusion of the zero-circulation range theorem. -/
theorem every_direction (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hm : MomentForm (translations ν T F w)) :
    translations ν T F w = ⊤ := by
  refine top_unique ?_
  intro z _ l d hl hd ht K _ _ y U _ A
  exact family_dense dom hν hf hm hl hd ht y _

/-- Even without the zero circulation hypothesis, all generated
directions belong to the translation space. -/
theorem generated_translations (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hw : ∀ i, curl Ω (w i) ∈ TestSpace Ω) :
    WallEvolution.generated dom (range w) ≤ translations ν T F w := by
  apply Returns.minimal (translations_closed ν T F w) _ (translations_stable dom hν hf w)
  rintro _ ⟨i,rfl⟩
  exact universal_le hν hf (Multiple.universal_mem i dom (hw i))

/-- The local criterion transfers the moment classification to the
fixed-data space via its own Euler return property. -/
theorem obstruction (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hw : ∀ i, curl Ω (w i) ∈ TestSpace Ω) (hs : LocallySaturating dom (range w)) :
    MomentForm (translations ν T F w) :=
  DiskControl.larger (AngularExample.moments_of_patch hs) (generated_translations dom hν hf hw)

end Planar.Interior.FixedWall
