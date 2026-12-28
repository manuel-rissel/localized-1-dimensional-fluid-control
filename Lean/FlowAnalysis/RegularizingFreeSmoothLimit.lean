module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RegularizingFreeL2Limit
public import FlowAnalysis.PhysicalSmoothRhsContinuity
public import FlowAnalysis.SmoothEvolutionLimit

@[expose] public section

/-!
# Constructing a regularizing free curve from smooth approximations

Energy-based L2 stability constructs the continuous initial trace. On each
positive time strip, uniform high-order bounds make the same approximations
Cauchy in every real Sobolev order. Their canonical complete-space limits
are coherent and determine one genuine smooth physical representative.
The actual nonlinear equation passes to this representative by the proved
Banach-valued derivative limit theorem.
-/

noncomputable section

namespace FlowAnalysis.RegularizingFreeSmoothLimit

open Set Filter TorusFourier TorusSobolev RealSmoothSobolev RoughPhysicalTrajectories
open SmoothSobolevLimit PhysicalSobolevLowering
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

local instance fastT2 : T2Space TorusL2 := fourier.isometry.isEmbedding.t2Space

private theorem inclusion_apply (s : ℝ) (hs : 0 ≤ s) (u : Sobolev s) :
    TorusSobolev.inclusion s hs u = u.val := rfl

variable {ν : ℝ} {x : Sobolev ((0 : ℕ) : ℝ)}
variable (xseq : ℕ → Sobolev ((0 : ℕ) : ℝ)) (D : ∀ n, RegularizingFreeCurve ν (xseq n))

/-- Only positive-delay spatial bounds are required in addition to the
actual approximating equations and convergence of the initial data. -/
def DelayedBounded : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → ∀ m : ℕ, ∃ M : ℝ, 0 ≤ M ∧
    ∀ n t, t ∈ Icc a b → ‖realize m ((D n).smoothState t)‖ ≤ M

def orderLimit (m : ℕ) (t : ℝ) : RealSmoothSobolev.Space m :=
  limUnder atTop (fun n => ofSmooth m ((D n).smoothState t))

theorem low_tendsto_on (hν : 0 < ν) (hx : Tendsto xseq atTop (𝓝 x))
    {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun n t => (realize 0 ((D n).smoothState t)).val)
      (fun t => (RegularizingFreeL2Limit.state xseq D t).val) atTop (Icc a b) := by
  have h := ((TorusSobolev.inclusion ((0 : ℕ) : ℝ) (by norm_num)).uniformContinuous.comp_tendstoUniformlyOn
    (RegularizingFreeL2Limit.tendstoUniformlyOn_state xseq D hν hx b)).mono
    (show Icc a b ⊆ Icc 0 b from fun _ ht => ⟨ha.le.trans ht.1, ht.2⟩)
  simp only [Function.comp_def, inclusion_apply] at h
  apply h.congr
  exact Eventually.of_forall (fun n t ht => congrArg Subtype.val
    ((D n).smooth_matches t (ha.trans_le ht.1)).symm)

theorem uniform_cauchy_order (hν : 0 < ν) (hx : Tendsto xseq atTop (𝓝 x))
    (hb : DelayedBounded xseq D) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (m : ℕ) :
    UniformCauchySeqOn (fun n t => ofSmooth m ((D n).smoothState t)) atTop (Icc a b) := by
  obtain ⟨M, hM, hMb⟩ := hb a b ha hab (2 * m)
  exact uniformCauchy_of_L2_and_high (fun n t => (D n).smoothState t) m
    (low_tendsto_on xseq D hν hx ha).uniformCauchySeqOn hM hMb

theorem orderLimit_tendsto (hν : 0 < ν) (hx : Tendsto xseq atTop (𝓝 x))
    (hb : DelayedBounded xseq D) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => ofSmooth m ((D n).smoothState t)) atTop (𝓝 (orderLimit xseq D m t)) := by
  have hc := uniform_cauchy_order xseq D hν hx hb
    (a := t / 2) (b := t + 1) (by linarith) (by linarith) m
  exact (hc.cauchySeq (show t ∈ Icc (t / 2) (t + 1) by constructor <;> linarith)).tendsto_limUnder

theorem orderLimit_coherent (hν : 0 < ν) (hx : Tendsto xseq atTop (𝓝 x))
    (hb : DelayedBounded xseq D) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    (orderLimit xseq D m t).val.val = (orderLimit xseq D 0 t).val.val := by
  have hm := ((RealSobolevScale.toL2 m).continuous.tendsto (orderLimit xseq D m t)).comp
    (orderLimit_tendsto xseq D hν hx hb m ht)
  have h0 := ((RealSobolevScale.toL2 0).continuous.tendsto (orderLimit xseq D 0 t)).comp
    (orderLimit_tendsto xseq D hν hx hb 0 ht)
  simp only [Function.comp_def, RealSobolevScale.toL2_apply] at hm h0
  exact tendsto_nhds_unique hm h0

def smoothState (hν : 0 < ν) (hx : Tendsto xseq atTop (𝓝 x))
    (hb : DelayedBounded xseq D) (t : ℝ) : SmoothField :=
  if ht : 0 < t then coherentField (fun m => orderLimit xseq D m t)
    (orderLimit_coherent xseq D hν hx hb ht) else 0

theorem realize_smoothState (hν : 0 < ν) (hx : Tendsto xseq atTop (𝓝 x))
    (hb : DelayedBounded xseq D) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    realize m (smoothState xseq D hν hx hb t) = (orderLimit xseq D m t).val := by
  rw [smoothState, dite_eq_left ht, realize_coherentField]

theorem smooth_matches (hν : 0 < ν) (hx : Tendsto xseq atTop (𝓝 x))
    (hb : DelayedBounded xseq D) {t : ℝ} (ht : 0 < t) :
    realize 0 (smoothState xseq D hν hx hb t) = RegularizingFreeL2Limit.state xseq D t := by
  rw [realize_smoothState xseq D hν hx hb 0 ht]
  have hs := ((ambient 0).continuous.tendsto (orderLimit xseq D 0 t)).comp
    (orderLimit_tendsto xseq D hν hx hb 0 ht)
  simp only [Function.comp_def, SmoothSobolevLimit.ambient_apply] at hs
  have heq (n : ℕ) : realize 0 ((D n).smoothState t) = (D n).state t :=
    (D n).smooth_matches t ht
  have hl : Tendsto (fun n => realize 0 ((D n).smoothState t)) atTop
      (𝓝 (RegularizingFreeL2Limit.state xseq D t)) := by
    simpa only [heq] using RegularizingFreeL2Limit.state_tendsto xseq D hν hx ht.le
  exact tendsto_nhds_unique hs hl

theorem tendstoUniformlyOn_smoothState (hν : 0 < ν) (hx : Tendsto xseq atTop (𝓝 x))
    (hb : DelayedBounded xseq D) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (m : ℕ) :
    TendstoUniformlyOn (fun n t => realize m ((D n).smoothState t))
      (fun t => realize m (smoothState xseq D hν hx hb t)) atTop (Icc a b) := by
  have hc := uniform_cauchy_order xseq D hν hx hb ha hab m
  have hu : TendstoUniformlyOn (fun n t => ofSmooth m ((D n).smoothState t))
      (orderLimit xseq D m) atTop (Icc a b) :=
    hc.tendstoUniformlyOn_of_tendsto (fun t ht => orderLimit_tendsto xseq D hν hx hb m
      (ha.trans_le ht.1))
  have hv := (ambient m).uniformContinuous.comp_tendstoUniformlyOn hu
  simp only [Function.comp_def, SmoothSobolevLimit.ambient_apply] at hv
  apply hv.congr_right
  intro t ht
  exact (realize_smoothState xseq D hν hx hb m (ha.trans_le ht.1)).symm

theorem smoothState_tendsto (hν : 0 < ν) (hx : Tendsto xseq atTop (𝓝 x))
    (hb : DelayedBounded xseq D) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => realize m ((D n).smoothState t)) atTop
      (𝓝 (realize m (smoothState xseq D hν hx hb t))) :=
  (tendstoUniformlyOn_smoothState xseq D hν hx hb
    (a := t / 2) (b := t + 1) (by linarith) (by linarith) m).tendsto_at
      (by constructor <;> linarith)

theorem smoothState_divergence (hν : 0 < ν) (hx : Tendsto xseq atTop (𝓝 x))
    (hb : DelayedBounded xseq D) {t : ℝ} (ht : 0 < t) :
    ∀ p, PhysicalStress.divergence (smoothState xseq D hν hx hb t : (ℝ × ℝ) → (ℝ × ℝ)) p = 0 := by
  apply PhysicalPhaseSpace.divergence_zero_of_projection_realize 0
  have hs := smoothState_tendsto xseq D hν hx hb 0 ht
  have hp := ((projection ((0 : ℕ) : ℝ)).continuous.tendsto _).comp hs
  change Tendsto (fun n => projection ((0 : ℕ) : ℝ) (realize 0 ((D n).smoothState t))) atTop
    (𝓝 (projection ((0 : ℕ) : ℝ) (realize 0 (smoothState xseq D hν hx hb t)))) at hp
  have heq (n : ℕ) : projection ((0 : ℕ) : ℝ) (realize 0 ((D n).smoothState t)) =
      realize 0 ((D n).smoothState t) :=
    PhysicalPhaseSpace.projection_realize 0 _ ((D n).divergence t ht)
  have hp' : Tendsto (fun n => realize 0 ((D n).smoothState t)) atTop
      (𝓝 (projection ((0 : ℕ) : ℝ) (realize 0 (smoothState xseq D hν hx hb t)))) := by
    simpa only [heq] using hp
  exact tendsto_nhds_unique hp' hs

theorem smoothState_equation (hν : 0 < ν) (hx : Tendsto xseq atTop (𝓝 x))
    (hb : DelayedBounded xseq D) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun q => realize m (smoothState xseq D hν hx hb q))
      (PhysicalControlReachability.rhs m ν (smoothState xseq D hν hx hb t) 0) t := by
  let : CompleteSpace (Sobolev (m : ℝ)) := completeSpace_of_nonneg (Nat.cast_nonneg m)
  let a : ℝ := t / 2
  let b : ℝ := t + 1
  have ha : 0 < a := by dsimp only [a]; linarith
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hit : t ∈ Ioo a b := by dsimp only [a, b]; constructor <;> linarith
  have hu (j : ℕ) := tendstoUniformlyOn_smoothState xseq D hν hx hb ha hab j
  have hf : TendstoUniformlyOn
      (fun (_ : ℕ) (_ : ℝ) => realize m (0 : SmoothField))
      (fun (_ : ℝ) => realize m (0 : SmoothField)) atTop (Icc a b) :=
    tendsto_const_nhds.tendstoUniformlyOn_const (Icc a b)
  obtain ⟨M, hM, hMb⟩ := hb a b ha hab (m + 2)
  have hr := SmoothEvolutionLimit.rhs_tendstoUniformlyOn hν.le hM m
    (fun n q => (D n).smoothState q) (fun _ _ => 0)
    (smoothState xseq D hν hx hb) (fun _ => 0) (hu (m + 2)) hf hMb
  have hc (n : ℕ) : ContinuousOn (fun q => PhysicalControlReachability.rhs m ν
      ((D n).smoothState q) 0) (Icc a b) :=
    PhysicalSmoothRhsContinuity.forced_continuousOn m hν.le ((D n).smoothState) (fun _ => 0)
      (fun q hq => ((D n).equation (m + 2) q (ha.trans_le hq.1)).continuousAt.continuousWithinAt)
      continuousOn_const
  have hrc := hr.continuousOn (Eventually.of_forall hc).frequently
  have hd := ClosedIntervalDerivativeLimit.hasDerivWithinAt_limit hab hrc
    (Eventually.of_forall (fun n q hq =>
      ((D n).equation m q (ha.trans_le hq.1)).hasDerivWithinAt))
    (fun q hq => (hu m).tendsto_at hq) hr (show t ∈ Icc a b from ⟨hit.1.le, hit.2.le⟩)
  exact hd.hasDerivAt (Icc_mem_nhds hit.1 hit.2)

/-- A genuine regularizing free curve, including the rough initial trace,
is constructed from the approximations and their delayed spatial bounds. -/
def curve (hν : 0 < ν) (hx : Tendsto xseq atTop (𝓝 x))
    (hb : DelayedBounded xseq D) : RegularizingFreeCurve ν x where
  state := RegularizingFreeL2Limit.state xseq D
  continuous := RegularizingFreeL2Limit.continuousOn_state xseq D hν hx
  initial := RegularizingFreeL2Limit.state_initial xseq D hν hx
  smoothState := smoothState xseq D hν hx hb
  smooth_matches _ ht := smooth_matches xseq D hν hx hb ht
  divergence _ ht := smoothState_divergence xseq D hν hx hb ht
  equation m _ ht := smoothState_equation xseq D hν hx hb m ht

/-- The exact uniform positive-delay energy constant passes to the limit;
there is no loss in the initial L2 energy budget. -/
theorem curve_norm_sq_le (hν : 0 < ν) (hx : Tendsto xseq atTop (𝓝 x))
    (hb : DelayedBounded xseq D) (m : ℕ) {t K : ℝ} (ht : 0 < t)
    (hK : ∀ n, ‖realize m ((D n).smoothState t)‖ ^ 2 ≤ K) :
    ‖realize m ((curve xseq D hν hx hb).smoothState t)‖ ^ 2 ≤ K :=
  le_of_tendsto ((smoothState_tendsto xseq D hν hx hb m ht).norm.pow 2)
    (Eventually.of_forall hK)

end FlowAnalysis.RegularizingFreeSmoothLimit
