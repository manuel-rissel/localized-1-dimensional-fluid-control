module

public import Planar.Multiple.Propagator
public import Planar.Multiple.Splice

/-! # Jumps at the initial time -/

@[expose] public noncomputable section
namespace Planar.Interior.Multiple
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : X Ω} {α : K → ι → ℝ → ℝ}
set_option maxHeartbeats 1500000

open Seed (Advance Program)
variable [CompactSpace K] {b : ℝ} {U V W : C(K,X Ω)} {E : Submodule ℝ (X Ω)}

/-- The effect of all jumps at the initial time, tested against reachable
families at arbitrarily small positive times. -/
def Initial (ν : ℝ) (F : ℝ → H Ω) (w : ι → X Ω) (U V : C(K,X Ω)) : Prop :=
  ∀ b : ℝ, 0 < b → MemLp F 2 (volume.restrict (Icc 0 b)) →
    ∀ Z ∈ closure (family K ν b U F w), Z + (V-U) ∈ closure (family K ν b U F w)

theorem Initial.add (hi : Initial ν F w U V) (hν : 0 < ν)
    {z : X Ω} (hz : z ∈ universal w) (A : C(K,ℝ)) :
    Initial ν F w U (V + A • ContinuousMap.const K z) := by
  intro b hb hf Z hZ
  rw [show Z + (V + A • ContinuousMap.const K z - U) =
    Z + (V - U) + A • ContinuousMap.const K z by abel]
  exact universal_le hν hb U hf hz _ (hi b hb hf Z hZ) A

/-- Delay the block of initial jumps until a small positive time.
Continuity of the free evolution gives convergence in the uniform norm.
The final time is held fixed throughout. -/
theorem first_leg (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (hi : Initial ν F w U V)
    (ha : ∀ k, Advance ν F 0 T (V k) (W k)) :
    W ∈ closure (family K ν T U F w) := by
  obtain ⟨S,hS⟩ := exists_flow dom hν hf
  have hc := hS.joint dom hν hf
  let r : ℝ → ℝ := fun t => (projIcc 0 T hT.le t).val
  have hr : Continuous r := continuous_subtype_val.comp continuous_projIcc
  have ht (t : ℝ) : r t ∈ Icc 0 T := (projIcc 0 T hT.le t).property
  have he (t : ℝ) (h : t ∈ Icc 0 T) : r t = t := by simp [r,projIcc_of_mem _ h]
  let f (p : ℝ × K) := S (r p.1) 0 (U p.2)
  have h₁ : Continuous f :=
    hc.comp_continuous (continuous_const.prodMk
      ((hr.comp continuous_fst).prodMk (U.continuous.comp continuous_snd)))
      (fun p => ⟨le_rfl,ht p.1⟩)
  let g (p : ℝ × K) := S T (r p.1) (f p + (V-U) p.2)
  have h₂ : Continuous g :=
    hc.comp_continuous ((hr.comp continuous_fst).prodMk
      (continuous_const.prodMk (h₁.add ((V-U).continuous.comp continuous_snd))))
      (fun p => ⟨(ht p.1).1,(ht p.1).2,le_rfl⟩)
  let G (t : ℝ) : C(K,X Ω) := ⟨fun k => g (t,k),h₂.comp (continuous_const.prodMk continuous_id)⟩
  have hG : Continuous G := ContinuousMap.continuous_of_continuous_uncurry _ h₂
  have h0 : G 0 = W := by
    apply ContinuousMap.ext
    intro k
    change S T (r 0) (S (r 0) 0 (U k) + (V-U) k) = W k
    rw [he 0 (left_mem_Icc.mpr hT.le),← Link.zero.mp (hS 0 0 le_rfl le_rfl hT.le (U k)),
      ContinuousMap.sub_apply,add_sub_cancel]
    exact Link.unique dom hν hf le_rfl hT.le le_rfl (hS _ _ le_rfl hT.le le_rfl _)
      ((Link.positive hT).mpr (ha k))
  rw [← h0]
  apply isClosed_closure.mem_of_tendsto (hG.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hT).filter_mono nhdsWithin_le_nhds]
    with b hb hbt
  change 0 < b at hb
  have hrb := he b ⟨hb.le,hbt.le⟩
  obtain ⟨Z,hZ,hz⟩ := unforced dom hν hf le_rfl hb hbt.le U w
  have hZ' : Z ∈ family K ν b U F w := by simpa using hZ
  have hfb := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hbt.le))
  refine advance_closure dom hν hb hbt hf (hi b hb hfb Z (subset_closure hZ')) ?_
  intro k
  have hb' := Link.unique dom hν hf le_rfl hb.le hbt.le
    (hS _ _ le_rfl hb.le hbt.le (U k)) ((Link.positive hb).mpr (hz k))
  change Advance ν F b T (Z k + (V-U) k) (S T (r b) (S (r b) 0 (U k) + (V-U) k))
  rw [hrb,hb']
  exact (Link.positive hbt).mp (hS _ _ hb.le hbt.le le_rfl _)

private theorem realized (dom : Domain Ω Γ) (hν : 0 < ν) (he : E ≤ universal w)
    (p : Program ν F E b U T V) (hb : b = 0) (hf : MemLp F 2 τ) :
    (T = 0 → Initial ν F w U V) ∧ (0 < T → V ∈ closure (family K ν T U F w)) := by
  induction p with
  | refl U =>
    refine ⟨fun _ _ _ _ _ h => ?_,fun h => (ne_of_gt h hb).elim⟩
    simpa using h
  | jump p hz A ih =>
    exact ⟨fun h => ((ih hf).1 h).add hν (he hz) A,
      fun h => universal_le hν h _ hf (he hz) _ ((ih hf).2 h) A⟩
  | @free s t U V W p hst ha ih =>
    have hs : 0 ≤ s := hb ▸ p.le
    have h := ih (hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hst.le)))
    refine ⟨fun ht => ((hs.trans_lt hst).ne' ht).elim,?_⟩
    intro ht
    rcases hs.eq_or_lt with e|e
    · subst s
      exact first_leg dom hν ht hf (h.1 rfl) ha
    exact advance_closure dom hν e hst hf (h.2 e) ha

/-- Finite sequences of free evolutions and continuous jumps in an
arbitrary subspace of available directions. There are no restrictions on
repeated jump times or on jumps at either endpoint. -/
theorem finite_jumps (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (he : E ≤ universal w) (p : Program ν F E 0 U T V) :
    V ∈ closure (family K ν T U F w) :=
  (realized dom hν he p rfl hf).2 hT

end Planar.Interior.Multiple
