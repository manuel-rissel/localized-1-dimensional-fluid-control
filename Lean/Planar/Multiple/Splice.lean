module

public import Planar.Multiple.Availability

/-! # Joining controls supported on consecutive intervals -/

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
variable {b : ℝ} {U V Y : C(K,X Ω)} {β : K → ι → ℝ → ℝ}

private theorem combine {f g : K → ℝ → ℝ} (hf : Seed.Coeff T f) (hg : Seed.Coeff T g) :
    Seed.Coeff T (fun k => f k + g k) := by
  obtain ⟨J,hJ,hJ',hf'⟩ := hf.common
  obtain ⟨L,hL,hL',hg'⟩ := hg.common
  have hc := hJ.union hL
  have hs := union_subset hJ' hL'
  have hu (k : K) : tsupport (f k + g k) ⊆ J ∪ L :=
    (tsupport_add _ _).trans (union_subset_union (hf' k) (hg' k))
  refine ⟨fun k => ⟨(hf.pulses k).smooth.add (hg.pulses k).smooth,
    hc.of_isClosed_subset (isClosed_tsupport _) (hu k),(hu k).trans hs⟩,
    ?_,⟨_,hc,hs,hu⟩⟩
  intro n
  refine ((hf.derivatives n).add (hg.derivatives n)).congr ?_
  intro p
  have h₁ : ContDiff ℝ n (f p.1) := (hf.pulses p.1).smooth.of_le (by simp)
  have h₂ : ContDiff ℝ n (g p.1) := (hg.pulses p.1).smooth.of_le (by simp)
  rw [iteratedDeriv_add h₁.contDiffAt h₂.contDiffAt]
  rfl

/-- Patch coefficients on consecutive open intervals, retaining smoothness
and a common compact support, even at the splice time. -/
theorem Packet.splice (ha : Packet b α) (hb : Packet (T-b) β)
    (hl : 0 < b) (hr : b < T) (F : ℝ → H Ω) (w : ι → X Ω) :
    ∃ γ, Packet T γ ∧ ∀ k,
      EqOn (drive F w (γ k)) (drive F w (α k)) (Icc 0 b) ∧
      EqOn (fun t => drive F w (γ k) (b+t)) (drive (fun t => F (b+t)) w (β k)) (Icc 0 (T-b)) := by
  obtain ⟨J,hJ,hsub,hj⟩ := ha.common
  have ha' : Packet T α := ha.shrink hJ (hsub.trans (Ioo_subset_Ioo le_rfl hr.le)) hj
  have hb' (i : ι) : Seed.Coeff T (fun k t => β k i (t-b)) := by
    simpa only [add_sub_cancel] using (hb i).shift hl.le
  refine ⟨fun k i => α k i + fun t => β k i (t-b),fun i => combine (ha' i) (hb' i),?_⟩
  intro k
  constructor
  · intro t ht
    have he (i : ι) : β k i (t-b) = 0 := Function.notMem_support.mp fun h =>
      (not_lt.mpr (sub_nonpos.mpr ht.2)) ((hb.pulses k i).support (subset_tsupport _ h)).1
    simp [drive,he]
  · intro t ht
    have he (i : ι) : α k i (b+t) = 0 := Function.notMem_support.mp fun h =>
      (not_lt.mpr (le_add_of_nonneg_right ht.1)) ((ha.pulses k i).support (subset_tsupport _ h)).2
    simp [drive,he]

/-- Actual endpoint families are stable under concatenation. -/
theorem joined (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hl : 0 < b) (hr : b < T) (hu : U ∈ family K ν b Y F w)
    (hv : V ∈ family K ν (T-b) U (fun t => F (b+t)) w) :
    V ∈ family K ν T Y F w := by
  obtain ⟨α,ha,hu⟩ := hu
  obtain ⟨β,hb,hv⟩ := hv
  obtain ⟨γ,hγ,hg⟩ := ha.splice hb hl hr F w
  obtain ⟨W,hw⟩ := solve dom hν (hl.trans hr) hf Y w hγ
  refine ⟨γ,hγ,?_⟩
  intro k
  obtain ⟨a,ha'⟩ := hu k
  obtain ⟨d,hd⟩ := hw k
  have hm := drive_mem (hγ.pulses k) hf w
  obtain ⟨d₁,hd₁,_⟩ := d.restrict_time hr.le
  obtain ⟨d₁',hd₁'⟩ := change_drive (hg k).1 d₁
  have hf₁ := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hr.le))
  have he : val Ω (U k) = d.U b :=
    ha'.trans (((a.unique d₁' dom hν (drive_mem (ha.pulses k) hf₁ w)).1
      ⟨hl.le,le_rfl⟩).trans (congrFun (hd₁'.trans hd₁) b))
  obtain ⟨d₂,hd₂,_⟩ := d.restart dom hm ⟨hl.le,hr.le⟩
  obtain ⟨d₂',hd₂'⟩ := change_drive (hg k).2 d₂
  have hv' := hv k
  rw [he] at hv'
  obtain ⟨a',ha''⟩ := hv'
  have hf₂ := shift_force hl.le hr.le le_rfl hf
  refine ⟨d,ha''.trans (((a'.unique d₂' dom hν (drive_mem (hb.pulses k) hf₂ w)).1
    ⟨sub_nonneg.mpr hr.le,le_rfl⟩).trans ?_)⟩
  simp only [hd₂',hd₂,add_sub_cancel]

variable {z : X Ω}

/-- Availability on arbitrary shrinking windows is equivalent to
preservation of all closed endpoint sets under continuous translations. -/
theorem available_iff (dom : Domain Ω Γ) : Available w z ↔ z ∈ universal w := by
  refine ⟨?_,available_of_universal dom⟩
  intro hz ν T hν hT F hf K _ _ y
  apply of_jump
  intro U hu A ε hε
  obtain ⟨_,_,he⟩ := earlier dom hν hT hf hu
  obtain ⟨d,_,hd,hd'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have h (j : ℕ) : ∃ b : ℝ, 0 < b ∧ b < T ∧ T-b < d j ∧
      ∃ V ∈ family K ν b y F w, dist V U < d j := by
    have h₁ : T - d j < T := sub_lt_self _ (hd j)
    have hs : ∀ᶠ b in 𝓝[<] T, b < T := self_mem_nhdsWithin
    obtain ⟨b,⟨V,hV,_,hv⟩,hb,ht,hj⟩ := ((he _ (hd j)).and
      ((eventually_gt_nhds hT).filter_mono nhdsWithin_le_nhds |>.and
        (hs.and ((eventually_gt_nhds h₁).filter_mono nhdsWithin_le_nhds)))).exists
    exact ⟨b,hb,ht,by linarith,V,hV,hv⟩
  choose b hb hbt hs V hV hv using h
  have hw : Windows T b (fun _ => T) :=
    ⟨fun j => (hb j).le,fun _ => le_rfl,hbt,squeeze_zero
      (fun j => sub_nonneg.mpr (hbt j).le) (fun j => (hs j).le) hd'⟩
  have ht := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun j => (hv j).le) hd')
  obtain ⟨Z,hZ,hz'⟩ := hz ν T hν F hf b (fun _ => T) hw K A V U ht
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp hz' ε hε).exists
  exact ⟨Z j,joined dom hν hf (hb j) (hbt j) (hV j) (hZ j), (dist_comm _ _).trans_lt hj⟩

theorem available_closed (dom : Domain Ω Γ) (w : ι → X Ω) : IsClosed {z | Available w z} := by
  simp_rw [available_iff dom]
  exact universal_closed w

end Planar.Interior.Multiple
