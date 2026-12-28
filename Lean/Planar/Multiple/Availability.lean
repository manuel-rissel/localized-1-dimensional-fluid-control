module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Multiple.Diagonal
public import Planar.WallEvolution.Rule

/-! # Availability in the moving-window formulation of the availability condition -/

@[expose] public noncomputable section
namespace Planar.Interior.Multiple
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : X Ω} {α : K → ι → ℝ → ℝ}
set_option maxHeartbeats 1500000

open Passage
open Seed (Advance)
variable {a b : ℕ → ℝ} {v u : C(K,X Ω)} {Y Z : ℕ → C(K,X Ω)} {z : X Ω}

/-- The availability test on the elapsed clock. Each control packet consists
of a jointly continuous family of smooth coefficients, including all
their time derivatives, supported in a common interior compact set. -/
def Available (w : ι → X Ω) (z : X Ω) : Prop :=
  ∀ ν T : ℝ, 0 < ν → ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Icc 0 T)) →
  ∀ a b : ℕ → ℝ, Windows T a b →
  ∀ (K : Type) [MetricSpace K] [CompactSpace K] (A : C(K,ℝ))
    (Y : ℕ → C(K,X Ω)) (v : C(K,X Ω)), Tendsto Y atTop (𝓝 v) →
  ∃ Z : ℕ → C(K,X Ω),
    (∀ j, Z j ∈ family K ν (b j - a j) (Y j) (fun t => F (a j+t)) w) ∧
    Tendsto Z atTop (𝓝 (v + A • ContinuousMap.const K z))

theorem actual_clock {l r : ℝ}
    (h : u ∈ family K ν (r-l) v (fun t => F (l+t)) w) :
    ∃ α : K → ι → ℝ → ℝ, (∀ k i, ContDiff ℝ ∞ (α k i)) ∧
      (∀ i (n : ℕ), Continuous (fun p : K × ℝ => iteratedDeriv n (α p.1 i) p.2)) ∧
      (∃ J : Set ℝ, IsCompact J ∧ J ⊆ Ioo l r ∧ ∀ k i, tsupport (α k i) ⊆ J) ∧
      ∀ k, ∃ s : EnergyVelocity Ω ν (r-l) (val Ω (v k)) (fun t => drive F w (α k) (l+t)),
        val Ω (u k) = s.U (r-l) := by
  obtain ⟨β,hβ,hs⟩ := h
  let α := fun k i t => β k i (t-l)
  refine ⟨α,fun k i => (hβ.pulses k i).smooth.comp (contDiff_id.sub contDiff_const),?_,?_,?_⟩
  · intro i n
    simp only [α,iteratedDeriv_comp_sub_const]
    exact ((hβ i).derivatives n).comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
  · obtain ⟨J,hc,hj,hsub⟩ := hβ.common
    refine ⟨(fun t => l+t) '' J,hc.image (continuous_const.add continuous_id),?_,?_⟩
    · rintro _ ⟨t,ht,rfl⟩
      have := hj ht
      exact ⟨lt_add_of_pos_right _ this.1,by linarith [this.2]⟩
    · intro k i t ht
      exact ⟨t-l,hsub k i (tsupport_comp_subset_preimage _ (continuous_id.sub continuous_const) ht),
        by simp⟩
  · intro k
    have he : (fun t => drive F w (α k) (l+t)) = drive (fun t => F (l+t)) w (β k) := by
      funext t
      simp [drive,α]
    rw [he]
    exact hs k

theorem unforced (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ T) (v : C(K,X Ω)) (w : ι → X Ω) :
    ∃ u ∈ family K ν (r-l) v (fun t => F (l+t)) w, ∀ k, Advance ν F l r (v k) (u k) := by
  let α := fun (_ : K) (_ : ι) (_ : ℝ) => (0:ℝ)
  have ha : Packet (r-l) α := fun _ => Seed.coeff_zero _
  obtain ⟨u,hu⟩ := solve dom hν (sub_pos.mpr hlr) (shift_force hl hlr.le hr hf) v w ha
  refine ⟨u,⟨α,ha,hu⟩,?_⟩
  intro k
  have he : drive (fun t => F (l+t)) w (α k) = fun t => F (l+t) :=
    funext (fun _ => drive_eq _ _ (fun _ => rfl))
  have hh := hu k
  rw [he] at hh
  exact hh

/-- Uniform free evolution on shrinking, possibly moving, intervals. -/
theorem free_short [CompactSpace K] (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hw : Windows T a b) (hy : Tendsto Y atTop (𝓝 v))
    (hz : ∀ j k, Advance ν F (a j) (b j) (Y j k) (Z j k)) :
    Tendsto Z atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hT := (hw.left 0).trans ((hw.apart 0).le.trans (hw.right 0))
  obtain ⟨δ,hδ,he⟩ := uniform_idle dom hν hT hf v hε
  filter_upwards [hw.short.eventually (gt_mem_nhds hδ),Metric.tendsto_nhds.mp hy _ hδ] with j hj hy
  exact (ContinuousMap.dist_lt_iff hε).mpr fun k =>
    he _ _ (hw.left j) (hw.apart j).le (hw.right j) hj _ hy k _ ((Link.positive (hw.apart j)).mpr (hz j k))

theorem available_of_universal (dom : Domain Ω Γ) (hz : z ∈ universal w) :
    Available w z := by
  intro ν T hν F hf a b hw K _ _ A Y v hy
  choose U hU hu using fun j =>
    unforced dom hν hf (hw.left j) (hw.apart j) (hw.right j) (Y j) w
  have ht := free_short dom hν hf hw hy hu
  let W := A • ContinuousMap.const K z
  have hclose (j : ℕ) : U j + W ∈ closure
      (family K ν (b j-a j) (Y j) (fun t => F (a j+t)) w) :=
    universal_le hν (sub_pos.mpr (hw.apart j)) (Y j)
      (shift_force (hw.left j) (hw.apart j).le (hw.right j) hf) hz _ (subset_closure (hU j)) A
  obtain ⟨d,_,hd,hd'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose Z hZ hz using fun j => Metric.mem_closure_iff.mp (hclose j) (d j) (hd j)
  refine ⟨Z,hZ,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have h := half_pos hε
  filter_upwards [hd'.eventually (gt_mem_nhds h), Metric.tendsto_nhds.mp ht _ h] with j hj hu
  refine (dist_triangle _ (U j + W) _).trans_lt ?_
  rw [dist_comm (Z j),dist_add_right]
  exact (add_lt_add ((hz j).trans hj) hu).trans_eq (add_halves ε)

theorem generated_is_available (dom : Domain Ω Γ)
    (hw : ∀ i, curl Ω (w i) ∈ TestSpace Ω)
    (hz : z ∈ WallEvolution.generated dom (range w)) : Available w z :=
  available_of_universal dom (WallEvolution.generated_available dom hw hz)

end Planar.Interior.Multiple
