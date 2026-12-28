module

public import Planar.InteriorProof.SeedProgram

/-! # A finite family of interior profiles -/

@[expose] public noncomputable section
namespace Planar.Interior.Multiple
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : X Ω} {α : K → ι → ℝ → ℝ}
set_option maxHeartbeats 1500000

/-- One jointly smooth-in-time coefficient family for each profile. -/
def Packet (T : ℝ) (α : K → ι → ℝ → ℝ) : Prop :=
  ∀ i : ι, Seed.Coeff T (fun k => α k i)

/-- The load (4.1), including the prescribed body force. -/
def drive (F : ℝ → H Ω) (w : ι → X Ω) (a : ι → ℝ → ℝ) (t : ℝ) : H Ω :=
  F t + ∑ i, a i t • (val Ω (w i))

variable {a : ι → ℝ → ℝ} {b : ℝ}

theorem drive_mem (ha : ∀ i, Pulse b (a i)) (hf : MemLp F 2 τ) (w : ι → X Ω) :
    MemLp (drive F w a) 2 τ := by
  have hm (i : ι) : MemLp (fun t => a i t • val Ω (w i)) 2 τ :=
    ((ha i).smooth.continuous.smul continuous_const).memLp_of_hasCompactSupport
      ((ha i).compact.smul_right (f' := fun _ => val Ω (w i)))
  exact hf.add (memLp_finsetSum _ (fun i _ => hm i))

theorem drive_eq (F : ℝ → H Ω) (w : ι → X Ω) {t : ℝ} (h : ∀ i, a i t = 0) :
    drive F w a t = F t := by simp [drive,h]

theorem tail (ha : ∀ i, Pulse b (a i)) (F : ℝ → H Ω) (w : ι → X Ω) :
    EqOn (drive F w a) F (Icc b T) := by
  intro t ht
  exact drive_eq F w fun i => Function.notMem_support.mp fun hn =>
    (not_lt.mpr ht.1) ((ha i).support (subset_tsupport _ hn)).2

omit [Fintype ι] in
theorem Packet.pulses (ha : Packet T α) (k : K) (i : ι) : Pulse T (α k i) := (ha i).pulses k

theorem Packet.common (ha : Packet T α) :
    ∃ J : Set ℝ, IsCompact J ∧ J ⊆ Ioo 0 T ∧ ∀ k i, tsupport (α k i) ⊆ J := by
  choose J hc hs hu using fun i => (ha i).common
  exact ⟨⋃ i, J i,isCompact_iUnion hc,iUnion_subset hs,fun k i =>
    (hu i k).trans (subset_iUnion J i)⟩

omit [Fintype ι] in
theorem Packet.shrink (ha : Packet T α) {J : Set ℝ} (hc : IsCompact J) (hs : J ⊆ Ioo 0 b)
    (hu : ∀ k i, tsupport (α k i) ⊆ J) : Packet b α := fun i =>
  ⟨fun k => ⟨(ha.pulses k i).smooth,(ha.pulses k i).compact,(hu k i).trans hs⟩,
    (ha i).derivatives,J,hc,hs,fun k => hu k i⟩

theorem Packet.add (ha : Packet T α) {β : ℝ → ℝ} (hb : Pulse T β)
    (A : C(K,ℝ)) (j : ι) (F : ℝ → H Ω) (w : ι → X Ω) :
    ∃ γ, Packet T γ ∧ ∀ k, drive F w (γ k) = load (drive F w (α k)) (val Ω (w j)) (A k • β) := by
  classical
  let B (i : ι) : C(K,ℝ) := if i = j then A else 0
  refine ⟨fun k i => α k i + B i k • β,fun i => (ha i).add hb (B i),?_⟩
  intro k
  funext t
  simp only [drive,load,Pi.add_apply,add_smul,Finset.sum_add_distrib,add_assoc]
  rw [Finset.sum_eq_single j (f := fun i => (B i k • β) t • val Ω (w i))]
  · simp [B]
  · intro i _ hi
    simp [B,hi]
  · simp

end Planar.Interior.Multiple
