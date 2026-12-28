module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FixedWall.Space

/-!
# Realizing a finite program on a fixed physical interval

Ordered free intervals may be separated by any number of jumps.
Use translations on prefixes of the test interval, delaying an initial
block of jumps by a vanishing positive time. The body force is always
the restriction of the original one, including during that delay.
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

open Seed (Advance Program)
open Multiple (exists_flow Link unforced advance_closure)
variable [CompactSpace K] {b L : ℝ} {U V W y : C(K,X Ω)} {E : Submodule ℝ (X Ω)}

private def Initial (ν L : ℝ) (F : ℝ → H Ω) (w : ι → X Ω) (U V : C(K,X Ω)) : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ L →
    ∀ Z ∈ closure (family K ν d U F w), Z + (V-U) ∈ closure (family K ν d U F w)

/-- Delay the block of initial jumps until a small positive time.
Continuity of the free evolution gives convergence in the uniform norm.
The final time is held fixed throughout. -/
private theorem first_leg (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (hi : Initial ν L F w U V) (hle : T ≤ L)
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
  refine advance_closure dom hν hb hbt hf (hi b hb (hbt.le.trans hle) Z (subset_closure hZ')) ?_
  intro k
  have hb' := Link.unique dom hν hf le_rfl hb.le hbt.le
    (hS _ _ le_rfl hb.le hbt.le (U k)) ((Link.positive hb).mpr (hz k))
  change Advance ν F b T (Z k + (V-U) k) (S T (r b) (S (r b) 0 (U k) + (V-U) k))
  rw [hrb,hb']
  exact (Link.positive hbt).mp (hS _ _ hb.le hbt.le le_rfl _)

private theorem realized (dom : Domain Ω Γ) (hν : 0 < ν)
    (he : ∀ d : ℝ, 0 < d → d ≤ L → E ≤ directions (family K ν d y F w))
    (p : Program ν F E b U T V) (hb : 0 ≤ b) (hy : b = 0 → y = U)
    (hu : 0 < b → U ∈ closure (family K ν b y F w)) (hle : T ≤ L) (hf : MemLp F 2 τ) :
    (T = 0 → Initial ν L F w y V) ∧ (0 < T → V ∈ closure (family K ν T y F w)) := by
  induction p with
  | refl U =>
    refine ⟨fun h _ _ _ _ hZ => ?_,hu⟩
    simpa only [hy h,sub_self,add_zero] using hZ
  | @jump s U V p z hz A ih =>
    have h := ih hy hu hle hf
    refine ⟨fun ht d hd hl Z hZ => ?_,fun ht => he _ ht hle hz _ (h.2 ht) A⟩
    rw [show Z + (V + A • ContinuousMap.const K z - y) =
      Z + (V - y) + A • ContinuousMap.const K z by abel]
    exact he d hd hl hz _ (h.1 ht d hd hl Z hZ) A
  | @free s t U V W p hst ha ih =>
    have hs : 0 ≤ s := hb.trans p.le
    have h := ih hy hu (hst.le.trans hle)
      (hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hst.le)))
    refine ⟨fun ht => ((hs.trans_lt hst).ne' ht).elim,?_⟩
    intro ht
    rcases hs.eq_or_lt with e|e
    · subst s
      exact first_leg dom hν ht hf (h.1 rfl) hle ha
    exact advance_closure dom hν e hst hf (h.2 e) ha

/-- Positive-time continuation of any reachable family, with permitted
translations restricted to the original interval. -/
theorem realize (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    {l d : ℝ} (hl : 0 ≤ l) (hd : l+d ≤ T) (hb : 0 < b)
    (hu : U ∈ closure (family K ν b y (fun t => F (l+t)) w))
    (he : E ≤ translations ν T F w)
    (p : Program ν (fun t => F (l+t)) E b U d V) :
    V ∈ closure (family K ν d y (fun t => F (l+t)) w) := by
  have h := hb.trans_le p.le
  exact (realized (L := d) dom hν
    (fun _ hs hsd => he.trans (translations_le hl hs (by linarith) y))
    p hb.le (fun h' => (hb.ne' h').elim) (fun _ => hu)
    le_rfl (shift hl h.le hd hf)).2 h

omit [Fintype ι] [CompactSpace K] in
private theorem elapsed {l r : ℝ} (p : Program ν F E l U r V) :
    Program ν (fun t => F (l+t)) E 0 U (r-l) V := by
  induction p with
  | refl => rw [sub_self]; exact .refl _ _
  | jump _ hz A ih => exact ih.jump hz A
  | @free s t U V W _ h ha ih =>
    refine ih.free (sub_lt_sub_right h _) ?_
    intro k
    have e : (fun a => F (l + (s-l+a))) = fun a => F (s+a) := by
      funext a
      rw [← add_assoc,add_sub_cancel]
    unfold Advance
    rw [sub_sub_sub_cancel_right,e]
    exact ha k

/-- Approximation by actual endpoint families on any interval in [0,T]. -/
theorem finite_jumps (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ T)
    (he : E ≤ translations ν T F w) (p : Program ν F E l U r V) :
    V ∈ closure (family K ν (r-l) U (fun t => F (l+t)) w) := by
  exact (realized (L := r-l) dom hν
    (fun _ hs hsd => he.trans (translations_le hl hs (by linarith) U))
    (elapsed p) le_rfl (fun _ => rfl) (fun h => (lt_irrefl _ h).elim) le_rfl
    (Passage.shift_force hl hlr.le hr hf)).2 (sub_pos.mpr hlr)

/-- Realization of a pulse program. The interval, including both potential
endpoint jump times, is specified in physical time. All parameters and
all coordinates share one compact interior support. -/
theorem finite_pulse_program (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ T)
    (p : Program ν F (space dom ν T F w) l U r V) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Z : C(K,X Ω)) (α : K → ι → ℝ → ℝ), dist V Z < ε ∧
      (∀ k i, ContDiff ℝ ∞ (α k i)) ∧
      (∀ i (n : ℕ), Continuous (fun p : K × ℝ => iteratedDeriv n (α p.1 i) p.2)) ∧
      (∃ J : Set ℝ, IsCompact J ∧ J ⊆ Ioo l r ∧ ∀ k i, tsupport (α k i) ⊆ J) ∧
      ∀ k, ∃ s : EnergyVelocity Ω ν (r-l) (val Ω (U k)) (fun t => drive F w (α k) (l+t)),
        val Ω (Z k) = s.U (r-l) := by
  obtain ⟨Z,hZ,he⟩ := Metric.mem_closure_iff.mp
    (finite_jumps dom hν hf hl hlr hr (space_le dom ν T F w) p) ε hε
  obtain ⟨α,hα⟩ := Multiple.actual_clock hZ
  exact ⟨Z,α,he,hα⟩

end Planar.Interior.FixedWall
