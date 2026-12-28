module
public import SingleControl.Theorems.PrimalTorusJoin

/-! # Fixed-data approximation using uniform energy translations -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.PrimalTorus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open PhysicalObservations (realization representativeField)
open ForcedEvolution (phase solution_restrict)
open ControlFoundations.WeakGluing (join join_solution join_terminal join_left join_right)
open Planar.Approximation (SignalsOn)
open Planar.Approximation.Periodic (M)
open Planar.FiniteControls (total)
open Planar.FixedMean
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder

variable {ι : Type} [Fintype ι] {G : ι → C(Torus,Registry.Plane)}
  {ν T a b ε : ℝ} {f : ℝ → L2} {x : L2} {K : Type} [TopologicalSpace K]


open RealSmoothSobolev (SmoothField)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open Planar.TorusCriterion (spanFamily)
open Planar.FourierControl (LocallySaturating)
variable {g : ι → SmoothField} [CompactSpace K]

/-- Reach any continuous family with the correct mean. Fix the free
endpoint before choosing a pulse, then use continuity to shift the start. -/
theorem reach_phase (hg : ∀ i, g i ∈ solenoidalFields)
    (hz : ∀ i, physicalMean (g i) = 0) (hs : LocallySaturating (spanFamily g))
    (D : Data (fun i => representativeField (g i)) ν T f) (hx : Velocity x)
    (hb : b ∈ Ioo 0 T) (z : C(K,Phase)) (hm : ∀ p, average (z p) = M x f b) (hε : 0 < ε) :
    ∃ a ∈ Ioo 0 b, ∃ α : K → ι → ℝ → ℝ, SignalsOn T a b α ∧
      ∀ p, ∃ v, Solution ν b x (total f (fun i => representativeField (g i)) (α p)) v ∧
        ordinaryL2Norm (v b - realization 1 (z p).val) < ε := by
  obtain ⟨u,hu,⟨d⟩⟩ := Planar.Periodic.order_one_data D.visc D.time hx D.force D.real
  obtain ⟨w,_,hwe⟩ := Planar.Periodic.order_one_continuous_phase d D.visc D.force
    (show b ∈ Ioc 0 T from ⟨hb.1,hb.2.le⟩)
  have hw := hwe b (left_mem_Icc.mpr hb.2.le)
  have hv := D.free_mean hx hu (show b ∈ Ioc 0 T from ⟨hb.1,hb.2.le⟩) _ hw
  let Z : C(K,L2) := ⟨fun p => realization 1 (z p).val - u b,
    ((realization 1).continuous.comp (continuous_subtype_val.comp z.continuous)).sub continuous_const⟩
  have hZ (p : K) : ∃ v ∈ Energy.Torus.space 1 .constant (spanFamily g), realization 1 v = Z p := by
    have hp : z p - w b ∈ zeroPhase := by
      rw [mem_zeroPhase,erase_eq_self_iff,average.map_sub,hm,hv,sub_self]
    rw [Energy.Torus.constant_one]
    refine ⟨_,exhaustion hg hz hs ((mem_zeroPhase_iff _).mp hp),?_⟩
    change realization 1 ((z p).val - (w b).val) = realization 1 (z p).val - u b
    rw [map_sub,hw]
  let R := Real.sqrt (period^2 * UniformPeriodic.cost T f)
  have hR : period^2 * UniformPeriodic.cost T f ≤ R^2 :=
    (Real.sq_sqrt (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))).ge
  obtain ⟨γ,_,hγ,δ,hδ,hjump⟩ := Increments.torus D.visc le_rfl D.time R hg Z hZ
    (isCompact_Icc.image_of_continuousOn hu.continuous)
    (by rintro _ ⟨t,ht,rfl⟩; exact hu.solenoidal _ ht) (half_pos hε)
  obtain ⟨a,ha,hd,he⟩ := start_near hu hb hδ (half_pos hε)
  obtain ⟨α,hα,h⟩ := hjump a b ⟨ha.1.le,ha.2,hb.2.le⟩ hd
  obtain ⟨hc,hsub⟩ := common_support T hα
  refine ⟨a,ha,α,hc,?_⟩
  intro p
  obtain ⟨v,hv',hp⟩ := h p ν ⟨le_rfl,le_rfl⟩ f ⟨D.force,D.real⟩ hR (u a)
    (mem_image_of_mem u ⟨ha.1.le,(ha.2.trans hb.2).le⟩)
  obtain ⟨hj,ht⟩ := prefix_join ha.1 ha.2 hb.2.le hu (hsub p) hv'
  refine ⟨_,hj,?_⟩
  rw [ht]
  exact (physical_triangle _ (u a) (u b) _).trans_lt
    ((add_lt_add (hp.trans hγ) he).trans_eq (add_halves ε))

end SingleControl.Theorems.PrimalTorus
