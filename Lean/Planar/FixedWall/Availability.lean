module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Multiple.Splice

/-!
# Fixed-data availability in the bounded domain

The viscosity, time horizon and body force are fixed. Translations are
tested on all subintervals of this one physical clock. We characterize
them by the moving-window property, including sequences of incoming
families converging in the strong uniform norm.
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

/-- The sequential availability property for the given body force. The control
coefficients in `family` are functions of elapsed time on each window. -/
def Available (ν T : ℝ) (F : ℝ → H Ω) (w : ι → X Ω) (z : X Ω) : Prop :=
  ∀ a b : ℕ → ℝ, Windows T a b →
  ∀ (K : Type) [MetricSpace K] [CompactSpace K] (A : C(K,ℝ))
    (Y : ℕ → C(K,X Ω)) (v : C(K,X Ω)), Tendsto Y atTop (𝓝 v) →
  ∃ Z : ℕ → C(K,X Ω),
    (∀ j, Z j ∈ family K ν (b j - a j) (Y j) (fun t => F (a j+t)) w) ∧
    Tendsto Z atTop (𝓝 (v + A • ContinuousMap.const K z))

/-- The same witnesses in absolute time, with one compact support per
interval for all parameters, coordinates and time derivatives. -/
theorem Available.physical [CompactSpace K] (hz : Available ν T F w z)
    {a b : ℕ → ℝ} (hw : Windows T a b) (A : C(K,ℝ))
    {Y : ℕ → C(K,X Ω)} {v : C(K,X Ω)} (hy : Tendsto Y atTop (𝓝 v)) :
    ∃ (Z : ℕ → C(K,X Ω)) (α : ℕ → K → ι → ℝ → ℝ),
      Tendsto Z atTop (𝓝 (v + A • ContinuousMap.const K z)) ∧
      ∀ j, (∀ k i, ContDiff ℝ ∞ (α j k i)) ∧
        (∀ i (n : ℕ), Continuous (fun p : K × ℝ => iteratedDeriv n (α j p.1 i) p.2)) ∧
        (∃ J : Set ℝ, IsCompact J ∧ J ⊆ Ioo (a j) (b j) ∧ ∀ k i, tsupport (α j k i) ⊆ J) ∧
        ∀ k, ∃ s : EnergyVelocity Ω ν (b j-a j) (val Ω (Y j k))
          (fun t => drive F w (α j k) (a j+t)), val Ω (Z j k) = s.U (b j-a j) := by
  obtain ⟨Z,hZ,ht⟩ := hz a b hw K A Y v hy
  choose α hα using fun j => Multiple.actual_clock (hZ j)
  exact ⟨Z,α,ht,hα⟩

/-- Closed-endpoint translations, restricted to physical intervals
starting at `l` and lasting `d` in the prescribed horizon. -/
def translations (ν T : ℝ) (F : ℝ → H Ω) (w : ι → X Ω) : Submodule ℝ (X Ω) where
  carrier := {z | ∀ l d : ℝ, 0 ≤ l → 0 < d → l+d ≤ T →
    ∀ (K : Type) [MetricSpace K] [CompactSpace K] (y : C(K,X Ω)),
      z ∈ directions (family K ν d y (fun t => F (l+t)) w)}
  zero_mem' := fun _ _ _ _ _ _ _ _ _ => Submodule.zero_mem _
  add_mem' := fun hx hy l d hl hd ht K _ _ y =>
    Submodule.add_mem _ (hx l d hl hd ht K y) (hy l d hl hd ht K y)
  smul_mem' := fun r _ hz l d hl hd ht K _ _ y =>
    Submodule.smul_mem _ r (hz l d hl hd ht K y)

theorem translations_le [CompactSpace K] {l d : ℝ} (hl : 0 ≤ l) (hd : 0 < d)
    (ht : l+d ≤ T) (y : C(K,X Ω)) :
    translations ν T F w ≤ directions (family K ν d y (fun t => F (l+t)) w) :=
  fun _ h => h l d hl hd ht K y

theorem translations_closed (ν T : ℝ) (F : ℝ → H Ω) (w : ι → X Ω) :
    IsClosed (translations ν T F w : Set (X Ω)) := by
  apply isClosed_of_closure_subset
  intro z hz l d hl hd ht K _ _ y
  exact closure_minimal (s := (translations ν T F w : Set (X Ω)))
    (t := (directions (family K ν d y (fun t => F (l+t)) w) : Set (X Ω)))
    (fun _ h => translations_le hl hd ht y h) (directions_closed _) hz

theorem shift {l d : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d) (ht : l+d ≤ T)
    (hf : MemLp F 2 τ) :
    MemLp (fun t => F (l+t)) 2 (volume.restrict (Icc 0 d)) := by
  simpa only [add_sub_cancel_left] using
    Passage.shift_force hl (le_add_of_nonneg_right hd) ht hf

/-- Universal translations remain available for the fixed experiment. -/
theorem universal_le (hν : 0 < ν) (hf : MemLp F 2 τ) :
    Multiple.universal w ≤ translations ν T F w :=
  fun _ h _ _ hl hd ht _ _ _ y => Multiple.universal_le hν hd y (shift hl hd.le ht hf) h

theorem available_of_translations (dom : Domain Ω Γ) (hν : 0 < ν)
    (hf : MemLp F 2 τ) (hz : z ∈ translations ν T F w) : Available ν T F w z := by
  intro a b hw K _ _ A Y v hy
  choose U hU hu using fun j =>
    Multiple.unforced dom hν hf (hw.left j) (hw.apart j) (hw.right j) (Y j) w
  have ht := Multiple.free_short dom hν hf hw hy hu
  let W := A • ContinuousMap.const K z
  have hclose (j : ℕ) : U j + W ∈ closure
      (family K ν (b j-a j) (Y j) (fun t => F (a j+t)) w) :=
    translations_le (hw.left j) (sub_pos.mpr (hw.apart j))
      (by simpa only [add_sub_cancel] using hw.right j) (Y j) hz _ (subset_closure (hU j)) A
  obtain ⟨d,_,hd,hd'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose Z hZ hz using fun j => Metric.mem_closure_iff.mp (hclose j) (d j) (hd j)
  refine ⟨Z,hZ,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have h := half_pos hε
  filter_upwards [hd'.eventually (gt_mem_nhds h),Metric.tendsto_nhds.mp ht _ h] with j hj hu
  refine (dist_triangle _ (U j + W) _).trans_lt ?_
  rw [dist_comm (Z j),dist_add_right]
  exact (add_lt_add ((hz j).trans hj) hu).trans_eq (add_halves ε)

/-- Splice a short pulse into the end of each test interval. The windows
used here end at `l+d`, and the translated forces agree on both clocks. -/
theorem available_iff (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ) :
    Available ν T F w z ↔ z ∈ translations ν T F w := by
  refine ⟨?_,available_of_translations dom hν hf⟩
  intro hz l d hl hd ht K _ _ y
  apply of_jump
  intro U hu A ε hε
  have hg := shift hl hd.le ht hf
  obtain ⟨_,_,he⟩ := Multiple.earlier dom hν hd hg hu
  obtain ⟨δ,_,hδ,hδ'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have h (j : ℕ) : ∃ b : ℝ, 0 < b ∧ b < d ∧ d-b < δ j ∧
      ∃ V ∈ family K ν b y (fun t => F (l+t)) w, dist V U < δ j := by
    have h₁ : d - δ j < d := sub_lt_self _ (hδ j)
    have hs : ∀ᶠ b in 𝓝[<] d, b < d := self_mem_nhdsWithin
    obtain ⟨b,⟨V,hV,_,hv⟩,hb,hbd,hj⟩ := ((he _ (hδ j)).and
      ((eventually_gt_nhds hd).filter_mono nhdsWithin_le_nhds |>.and
        (hs.and ((eventually_gt_nhds h₁).filter_mono nhdsWithin_le_nhds)))).exists
    exact ⟨b,hb,hbd,by linarith,V,hV,hv⟩
  choose b hb hbd hs V hV hv using h
  have hw : Windows T (fun j => l+b j) (fun _ => l+d) := by
    refine ⟨fun j => add_nonneg hl (hb j).le,fun _ => ht,
      fun j => add_lt_add_right (hbd j) l,?_⟩
    simp only [add_sub_add_left_eq_sub]
    exact squeeze_zero (fun j => sub_nonneg.mpr (hbd j).le) (fun j => (hs j).le) hδ'
  have hV' := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun j => (hv j).le) hδ')
  obtain ⟨Z,hZ,hz'⟩ := hz _ _ hw K A V U hV'
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp hz' ε hε).exists
  refine ⟨Z j,Multiple.joined dom hν hg (hb j) (hbd j) (hV j) ?_,(dist_comm _ _).trans_lt hj⟩
  simpa only [add_sub_add_left_eq_sub,add_assoc] using hZ j

theorem available_closed (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (w : ι → X Ω) : IsClosed {z | Available ν T F w z} := by
  simp_rw [available_iff dom hν hf]
  exact translations_closed ν T F w

end Planar.Interior.FixedWall
