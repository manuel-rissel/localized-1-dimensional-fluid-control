module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PairedMesh
public import ControlFoundations.ForcedStability
public import ControlFoundations.FamilySplitting
public import FlowAnalysis.CanonicalFreeEndpoint

/-!
# Local estimates for comparison with a smooth reference

At each point of a smooth reference curve the unforced flow has a
short interval with high bound M+1. This interval may depend on the
reference. Only the bound M+1 enters the exponential amplification.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.PairedReference

open Set Filter Families PairedMesh
open FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalForcedReference DerivativeEnergyNorm PhysicalEndpointExtension
open CanonicalFreeEndpoint
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {X : Type*} [PseudoMetricSpace X] {K : Type*} {m : ℕ}
    {ν T M C s : ℝ}

/-- The derivative-energy norm dominates the Sobolev distance to a
smooth comparison field, even for a nonsmooth real initial datum. -/
theorem norm_le_energy (m : ℕ) (x : Sobolev (m:ℝ)) (hx : TorusReal.IsReal x.val)
    (v : SmoothField) : ‖x - realize m v‖ ≤ energyNorm m (x - realize m v) := by
  have ht := (SobolevFourierTail.smoothApproximation_box_tendsto m x hx).sub
    (tendsto_const_nhds (x := realize m v))
  apply le_of_tendsto_of_tendsto ht.norm (((energyNorm_continuous m).tendsto _).comp ht)
  filter_upwards with n
  simp only [Function.comp_apply,← map_sub]
  exact norm_realize_le_energyNorm _ _

private theorem high_short_aux {Y : Type*} [NormedAddCommGroup Y]
    [TopologicalSpace K] [CompactSpace K] (f : K → Y) (hf : Continuous f) (F : ℝ → Y → Y)
    (hF : ∀ t, F 0 (f t) = f t)
    (hj : ∀ t, ContinuousAt (fun p : ℝ × Y => F p.1 p.2) (0,f t))
    (hb : ∀ t, ‖f t‖ ≤ M) :
    ∃ H > 0, ∀ t, ∀ b ∈ Icc (0:ℝ) H, ‖F b (f t)‖ ≤ M+1 := by
  let P : ℝ × K → ℝ × Y := fun z => (z.1,f z.2)
  have hc : Continuous P := continuous_fst.prodMk (hf.comp continuous_snd)
  let A := {z : ℝ × K | ‖F (P z).1 (P z).2‖ < M+1}
  have hsub : ({0} : Set ℝ) ×ˢ (univ : Set K) ⊆ interior A := by
    rintro ⟨a,t⟩ ⟨ha,_⟩
    change a = 0 at ha
    subst a
    have hcont : ContinuousAt (fun z => ‖F (P z).1 (P z).2‖) (0,t) :=
      ((hj t).comp (f := P) (x := (0,t)) hc.continuousAt).norm
    have hzero : ‖F 0 (f t)‖ < M+1 := by
      rw [hF]
      exact (hb t).trans_lt (lt_add_one _)
    exact mem_interior_iff_mem_nhds.mpr (hcont.eventually (Iio_mem_nhds hzero))
  obtain ⟨U,V,hU,_,h₀,hV,h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hsub
  obtain ⟨η,hη,hηU⟩ := Metric.isOpen_iff.mp hU 0 (h₀ (mem_singleton _))
  refine ⟨η/2,half_pos hη,?_⟩
  intro t b hb'
  have hu : b ∈ U := hηU (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hb'.1]
    exact hb'.2.trans_lt (half_lt_self hη))
  have hf' : (b,t) ∈ A := interior_subset (h (show (b,t) ∈ U ×ˢ V from ⟨hu,hV (mem_univ _)⟩))
  exact le_of_lt hf'

set_option maxHeartbeats 450000 in
theorem high_short (D : SmoothFreeEvolution.Data ν) (hν : 0 < ν) (m : ℕ) (hm : 4 ≤ m)
    (v : Reference ν T) (hb : ∀ t ∈ Icc (0:ℝ) T, ‖realize m (v.state t)‖ ≤ M) :
    ∃ H > 0, ∀ t ∈ Icc (0:ℝ) T, ∀ b ∈ Icc (0:ℝ) H,
      ‖realize m (D.curve (v.state t) b)‖ ≤ M+1 := by
  let Ψ := endpoint hν D m
  let F := extend (m:ℝ) Ψ
  obtain ⟨hF,_,hj⟩ := extension_conditions D m Ψ (endpoint_compatible hν D m)
    (endpoint_continuous hν D m) (endpoint_joint_zero hν D m hm)
  let f := fun t : Icc (0:ℝ) T => realize m (v.state t)
  have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp (v.state_continuousOn m)
  have h₀ : ∀ t, F 0 (f t) = f t := by
    intro t
    exact (hF 0 le_rfl (v.state t) (v.divergence t t.property)).trans
      (congrArg (realize m) (D.initial _))
  obtain ⟨H,hH,h⟩ := high_short_aux f hf F h₀
    (fun t => hj _ (realize_mem_smoothStates m _ (v.divergence t t.property)))
    (fun t => hb _ t.property)
  refine ⟨H,hH,?_⟩
  intro t ht b hb'
  rw [← hF b hb'.1 _ (v.divergence t ht)]
  exact h ⟨t,ht⟩ b hb'

/-- A single free arc is allowed to include the fixed external force.
The quantity Q is its cumulative squared cost including the coefficient
in the energy inequality. The comparison is conditional only on the
smallness threshold for the differential inequality. -/
def FreeComparison (e : Evolution X) (eval : X → K → Sobolev (m:ℝ))
    (D : SmoothFreeEvolution.Data ν) (Q : ℝ → ℝ) (M C : ℝ) : Prop :=
  ∀ a Δ : ℝ, 0 ≤ a → 0 < Δ → a+Δ ≤ e.terminalTime → ∀ x : X,
    ∃ y, Shortens e a (a+Δ) x y ∧
      ∀ p : K, ∀ w : SmoothField, w ∈ solenoidalFields →
        (∀ t ∈ Icc (0:ℝ) Δ, ‖realize (m+3) (D.curve w t)‖ ≤ M+1) →
        Real.exp (C*Δ) * (energyNorm m (eval x p - realize m w)^2 + (Q (a+Δ) - Q a)) < 1/2 →
        energyNorm m (eval y p - realize m (D.curve w Δ))^2 ≤
          Real.exp (C*Δ) * (energyNorm m (eval x p - realize m w)^2 + (Q (a+Δ) - Q a))

/-- Only projected instantaneous force directions are required of the
rapid relation. The jumps are applied to actual incoming families. -/
def Jumps (e : Evolution X) (eval : X → K → Sobolev (m:ℝ))
    (v : K → Reference ν T) : Prop :=
  ∀ t ∈ Icc (0:ℝ) T, ∀ Δ : ℝ, 0 < Δ → ∀ y : X, ∃ z : X, e.Relates y z ∧
    ∀ p : K, eval z p = eval y p + Δ • projection (m:ℝ) (realize m (field (v p).force t))

/-- One reference supplies both the splitting defect and the high
bound for the unforced comparison on each small interval. -/
structure Local (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (v : Reference ν T) (M L H : ℝ) : Prop where
  high : ∀ t ∈ Icc (0:ℝ) T, ∀ b ∈ Icc (0:ℝ) H,
    ‖realize (m+3) (D.curve (v.state t) b)‖ ≤ M+1
  defect : ∀ Δ : ℝ, 0 < Δ → Δ ≤ H → ∀ t ∈ Icc (0:ℝ) T, t+Δ ≤ T →
    energyNorm m (realize m (D.curve (v.state t) Δ) +
      Δ • projection (m:ℝ) (realize m (field v.force t)) -
      realize m (v.state (t+Δ))) ≤ L*Δ^2

theorem local_estimate (D : SmoothFreeEvolution.Data ν) (hν : 0 < ν) (m : ℕ) (hm : 1 ≤ m)
    (v : Reference ν T) (hb : ∀ t ∈ Icc (0:ℝ) T, ‖realize (m+3) (v.state t)‖ ≤ M) :
    ∃ L ≥ 0, ∃ H > 0, Local D m v M L H := by
  obtain ⟨H,hH,h⟩ := high_short D hν (m+3) (by omega) v hb
  obtain ⟨A,hA,hvA⟩ := v.exists_state_bound (m+4)
  obtain ⟨F,hF,hfF⟩ := exists_physical_force_bound v.force (m+2) T
  obtain ⟨L,hL,hflip⟩ := exists_physical_force_lipschitz v.force m T
  let B := PhysicalSplittingDefect.defectConstant m ν A F L
  have hB : 0 ≤ B := PhysicalSplittingDefect.defectConstant_nonneg m hν.le hA hF hL
  refine ⟨comparisonConstant m * B,mul_nonneg (comparisonConstant_nonneg _) hB,
    min H (PhysicalSplittingDefect.stepThreshold m A),
    lt_min hH (PhysicalSplittingDefect.stepThreshold_pos _ _),
    fun t ht b hb' => h t ht b ⟨hb'.1,hb'.2.trans (min_le_left _ _)⟩,?_⟩
  intro Δ hΔ hs t ht hend
  have hw : ∀ r ∈ Icc t (t+Δ), r ∈ Icc (0:ℝ) T :=
    fun _ hr => ⟨ht.1.trans hr.1,hr.2.trans hend⟩
  have hd := PhysicalSplittingDefect.window_defect_le D m hν.le hA hF hL hΔ
    (hs.trans (min_le_right _ _)) v.state (field v.force) (v.divergence t ht)
    (fun r hr => v.hasDerivAt m r (hw r hr))
    (fun r hr => v.hasDerivAt (m+2) r (hw r hr))
    (fun r hr => hvA r (hw r hr)) (fun r hr => hfF r (hw r hr))
    (fun r hr => by
      simpa only [abs_of_nonneg (sub_nonneg.mpr hr.1)] using hflip t ht r (hw r hr))
  rw [mul_assoc (comparisonConstant m)]
  exact (energyNorm_le m _).trans (mul_le_mul_of_nonneg_left hd (comparisonConstant_nonneg m))

theorem local_finite (D : SmoothFreeEvolution.Data ν) (hν : 0 < ν) (m : ℕ) (hm : 1 ≤ m)
    (v : K → Reference ν T) (hb : ∀ p, ∀ t ∈ Icc (0:ℝ) T, ‖realize (m+3) ((v p).state t)‖ ≤ M)
    (S : Finset K) : ∃ L ≥ 0, ∃ H > 0, ∀ p ∈ S, Local D m (v p) M L H := by
  classical
  choose L hL H hH h using fun p => local_estimate D hν m hm (v p) (hb p)
  obtain ⟨A,hA⟩ := (S.image L).exists_le
  have hsmall : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ p ∈ S, b < H p :=
    (eventually_all_finset S).mpr (fun p _ => nhdsWithin_le_nhds (Iio_mem_nhds (hH p)))
  obtain ⟨b,hb',hsm⟩ := (eventually_mem_nhdsWithin.and hsmall).exists
  refine ⟨max 0 A,le_max_left _ _,b,hb',?_⟩
  intro p hp
  have hle : L p ≤ max 0 A := (hA _ (Finset.mem_image_of_mem _ hp)).trans (le_max_right _ _)
  exact ⟨fun t ht s hs => (h p).high t ht s ⟨hs.1,hs.2.trans (hsm p hp).le⟩,
    fun Δ hΔ hh t ht hend => ((h p).defect Δ hΔ (hh.trans (hsm p hp).le) t ht hend).trans
      (mul_le_mul_of_nonneg_right hle (sq_nonneg _))⟩

end ControlFoundations.PairedReference
