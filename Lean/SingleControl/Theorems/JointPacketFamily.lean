module
public import SingleControl.Theorems.JointPacketClock

/-! # Prescribed compact families on the same signed clock -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate SingleControl.Cone.Passive
open scoped Topology ContDiff

variable {Ω E Γ : Set Plane} {dom : Domain (interior Ω) Γ}
    {c : Arcs (interior Ω) Γ} {p : Densities c} {I : Law p}
    {L δ t h u τ T M N α l Q gain r R B₁ B₂ J O R₀ D A : ℝ}
    {K K₀ U : Set ℝ} {φ b ψ χ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f Ω E δ} {v₀ : Setup f c p I.φ}
    {B : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B F U} {q : Window B U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior Ω) E δ R₀}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ} {Φ : Inlet.Fibre p t → ℝ → ℝ} {G : LevelGrid K₀ K h}
variable {ι : Type} [Fintype ι] {Ψ : ι → ℝ → ℝ}
open SingleControl.WavePacket SingleControl.WavePacket.Word
open SingleControl.Pulse
open scoped InnerProductSpace
variable [Live I B j U] {W G : List (Leg q.levels)} {η : ℕ → ℝ}
  {plan : JointGridPlan tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ gain r R B₂ J O}
  {a₀ b₁ S : ℝ}

variable {P : Type} [TopologicalSpace P] {β : ι → P → ℝ → ℝ}

theorem joint_coefficient_bound [CompactSpace P]
    (hc : ∀ i, Continuous (fun z : P × ℝ => β i z.1 z.2)) (a₀ b₁ : ℝ) :
    ∃ O ≥ 0, ∀ i x, ∀ t ∈ Icc a₀ b₁, |β i x t| ≤ O := by
  have hk : IsCompact ((univ : Set P) ×ˢ Icc a₀ b₁) := isCompact_univ.prod isCompact_Icc
  choose D hD using fun i => hk.exists_bound_of_continuousOn (hc i).continuousOn
  refine ⟨∑ i, |D i|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro i x t ht
  rw [← Real.norm_eq_abs]
  exact ((hD i (x,t) ⟨mem_univ _,ht⟩).trans (le_abs_self _)).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (D j)) (Finset.mem_univ i))

omit [Fintype ι] in
theorem joint_coefficient_limit
    (hc : ∀ i, Continuous (fun z : P × ℝ => β i z.1 z.2)) (a₀ b₁ : ℝ)
    {x : ℕ → P} {y : P} (hy : Tendsto x atTop (𝓝 y)) (i : ι) :
    TendstoUniformlyOn (fun n => β i (x n)) (β i y) atTop (Icc a₀ b₁) := by
  let g (z : P) : C(Icc a₀ b₁,ℝ) :=
    ⟨fun t => β i z t,(hc i).comp (continuous_const.prodMk continuous_subtype_val)⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _
    ((hc i).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have h := (hg.tendsto y).comp hy
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn
  intro t hmem
  rw [dist_comm]
  exact (ContinuousMap.dist_apply_le_dist (f := g (x n)) (g := g y) ⟨t,hmem⟩).trans_lt hn

namespace JointClock
variable (C : JointClock plan W G T D S a₀ b₁)

def amplitudes (β : ι → P → ℝ → ℝ) (n : ℕ) (l : Fin (C.k n)) (x : P) (i : ι) :=
  β i x (C.stamp n l)

omit [TopologicalSpace P] in
theorem amplitudes_bound (hb : ∀ i x, ∀ t ∈ Icc a₀ b₁, |β i x t| ≤ O)
    (n : ℕ) (l : Fin (C.k n)) (x : P) (i : ι) :
    |C.amplitudes β n l x i| ≤ O :=
  hb i x _ (C.span n l)

omit [TopologicalSpace P] in
/-- The actual level multiplier and the nonnegative extra multiplier
for the cone step. -/
theorem admissible (hb : ∀ i x, ∀ t ∈ Icc a₀ b₁, |β i x t| ≤ O)
    (n : ℕ) (l : Fin (C.k n)) (x : P) :
    let src := (C.trial n).sources
    let d := C.amplitudes β n l x
    (∀ k ∈ src.grid.cells, |∑ i, d i * src.strength i k| ≤ 1) ∧
    (∀ v, |src.combined d v| ≤ 1) ∧
    (∀ v, 1 + src.combined d v ∈ Icc (0:ℝ) 2) := by
  intro src d
  have hd := C.amplitudes_bound hb n l x
  have h := src.combined_bound d hd
  refine ⟨src.coefficient_bound d hd,h,?_⟩
  intro v
  obtain ⟨hl,hu⟩ := abs_le.mp (h v)
  constructor <;> linarith

theorem passive (n : ℕ) (l : Fin (C.k n)) (d : ι → ℝ) :
    let src := (C.trial n).sources
    let s := C.slot n l
    PassiveFlux s (src.state s d)
      (Calibration.signedDrift (driftPulse b s) v₀.Y₀ (src.state s d) - src.gradient s d) ∧
    (∀ v ∈ Flux.times s.stop s.r, TracePair (src.state s d v) (src.gradient s d v)
      (wallPulse b s 1 v • Cone.Passive.pairing dom (src.wall d))) ∧
    (⇑(src.wall d) =ᵐ[Cone.Inlet.ds c] fun y => I.φ y * src.combined d (p.u y)) := by
  intro src s
  exact ⟨src.passive ((C.timed n).radius l) d,
    fun _ hv => src.trace ((C.timed n).radius l) d hv,src.wall_ae d⟩

/-- The limiting wall input and the actual transported samples are tested
along the same subsequence, for every convergent choice of parameters. -/
theorem convergence (hc : ∀ i, Continuous (fun z : P × ℝ => β i z.1 z.2))
    {x : ℕ → P} {y : P} (hy : Tendsto x atTop (𝓝 y)) :
    let cont : ∀ i, Continuous (β i y) :=
      fun i => (hc i).comp (continuous_const.prodMk continuous_id)
    (∀ i, TendstoUniformlyOn
      (fun n => Calibration.heldCoefficient a₀ (C.η n) (C.stamp n) (β i (x n)))
      (β i y) atTop (Ioc a₀ b₁)) ∧
    (∀ v : Calibration.WallSpaceTime (volume.restrict (Ioc a₀ b₁)) L,
      Tendsto (fun n => ⟪C.limit.step a₀ b₁ n (C.stamp n) (fun i => β i (x n)),v⟫_ℝ) atTop
        (𝓝 ⟪C.limit.target a₀ b₁ (β := fun i => β i y) cont,v⟫_ℝ)) ∧
    ∀ (v : Scalar (interior Ω)) (t : ℝ),
      Tendsto (fun n => ∑ l, if C.stamp n l ≤ t then
        ⟪recover dom (C.sent n l (C.amplitudes β n l (x n))),recover dom v⟫_ℝ else 0) atTop
        (𝓝 (∫ t' in Ioc a₀ b₁ ∩ Iic t, ∑ i, β i y t' *
          (functional dom (C.limit.y i) v + Calibration.wallLoad tube dom (C.limit.e i) v))) := by
  intro cont
  have hu := joint_coefficient_limit hc a₀ b₁ hy
  exact ⟨C.uniform_steps cont hu,C.weak_product cont hu,C.incoming cont hu⟩

end JointClock
end SingleControl.SignedRealization
