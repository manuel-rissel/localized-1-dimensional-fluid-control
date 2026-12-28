module
public import SingleControl.Theorems.JointPacketLimit

/-! # Product limit for a finite list with jointly varying amplitudes -/

@[expose] public noncomputable section
namespace SingleControl.Calibration.JointLimit
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

variable {ι : Type} [Fintype ι] {L δ σ : ℝ} {A E Γ : Set Plane} {f : Frame L}
  {ξ : Plane → ℝ} {B M K A₀ θ r R : ℝ} {ψ : ι → ℝ → ℝ}
  {dom : Domain (interior A) Γ} {tube : Tube f A E δ}
  {c : Arcs (interior A) Γ} {y : ι → Cone.Rough.BoundaryData c}

variable {h : ℕ → ℝ} {z : ι → ℕ → Scalar (interior A)}
  (J : JointLimit tube dom c σ B M K A₀ θ r R ψ h z)
  {a b : ℝ} {N : ℕ → ℕ} {s : ∀ n, Fin (N n) → ℝ}
  {β : ι → ℝ → ℝ} {β' : ι → ℕ → ℝ → ℝ}


def step (a b : ℝ) (n : ℕ) {k : ℕ} (s : Fin k → ℝ) (β : ι → ℝ → ℝ) :
    WallSpaceTime (volume.restrict (Ioc a b)) L :=
  ∑ i, heldWall a b (h n) s (β i) (J.Ψ i + J.w i n)

def target (a b : ℝ) (hc : ∀ i, Continuous (β i)) :
    WallSpaceTime (volume.restrict (Ioc a b)) L :=
  ∑ i, wallTensor ((windowCoefficient_mem a b (hc i)).toLp _) (J.Ψ i + J.e i)

theorem step_ae (a b : ℝ) (n : ℕ) {k : ℕ} (s : Fin k → ℝ) (β : ι → ℝ → ℝ) :
    ⇑(J.step a b n s β) =ᵐ[(volume.restrict (Ioc a b)).prod
      (volume.restrict (Ico (0:ℝ) L))] fun u =>
        ∑ i, heldCoefficient a (h n) s (β i) u.1 * (fullTrace f σ (ψ i) u.2 + J.w i n u.2) := by
  let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ico (0:ℝ) L))
  have he : ∀ᵐ u ∂μ, ∀ i, heldWall a b (h n) s (β i) (J.Ψ i + J.w i n) u =
      heldCoefficient a (h n) s (β i) u.1 * (fullTrace f σ (ψ i) u.2 + J.w i n u.2) := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [heldWall_ae a b (h n) s (β i) (J.Ψ i + J.w i n),
      Measure.quasiMeasurePreserving_snd.ae (J.profile i),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add (J.Ψ i) (J.w i n))] with u hu hψ hw
    rw [hu,hw,Pi.add_apply,hψ]
  unfold step
  filter_upwards [he,Lp.coeFn_finsetSum Finset.univ
    (fun i => heldWall a b (h n) s (β i) (J.Ψ i + J.w i n))] with u hu hh
  rw [hh,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hu i

theorem target_ae (a b : ℝ) (hc : ∀ i, Continuous (β i)) :
    ⇑(J.target a b hc) =ᵐ[(volume.restrict (Ioc a b)).prod
      (volume.restrict (Ico (0:ℝ) L))] fun u =>
        ∑ i, β i u.1 * (fullTrace f σ (ψ i) u.2 + J.e i u.2) := by
  let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ico (0:ℝ) L))
  have he : ∀ᵐ u ∂μ, ∀ i, wallTensor ((windowCoefficient_mem a b (hc i)).toLp _)
      (J.Ψ i + J.e i) u = β i u.1 * (fullTrace f σ (ψ i) u.2 + J.e i u.2) := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [wallTensor_ae ((windowCoefficient_mem a b (hc i)).toLp _) (J.Ψ i + J.e i),
      Measure.quasiMeasurePreserving_fst.ae (windowCoefficient_mem a b (hc i)).coeFn_toLp,
      Measure.quasiMeasurePreserving_snd.ae (J.profile i),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add (J.Ψ i) (J.e i))] with u hu ht hψ hw
    rw [hu,hw,Pi.add_apply,hψ,ht]
  unfold target
  filter_upwards [he,Lp.coeFn_finsetSum Finset.univ
    (fun i => wallTensor ((windowCoefficient_mem a b (hc i)).toLp _) (J.Ψ i + J.e i))] with u hu hh
  rw [hh,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hu i

/-- No extraction after the coefficient sequence is chosen. The tests
range over the entire product L² space. -/
theorem weak_product
    (hn : ∀ᶠ n in atTop, a + N n*h n = b)
    (hs : ∀ᶠ n in atTop, ∀ j, s n j ∈ Ioc (a+h n*j.val) (a+h n*j.val+h n))
    (hc : ∀ i, Continuous (β i)) (hu : ∀ i, TendstoUniformlyOn (β' i) (β i) atTop (Icc a b))
    (v : WallSpaceTime (volume.restrict (Ioc a b)) L) :
    Tendsto (fun n => ⟪J.step a b n (s n) (fun i => β' i n),v⟫_ℝ) atTop
      (𝓝 ⟪J.target a b hc,v⟫_ℝ) := by
  simp only [step,target,sum_inner]
  exact tendsto_finsetSum _ fun i _ => heldWall_weak J.mesh hn hs (hc i) (hu i) (J.Ψ i)
    (Eventually.of_forall fun n => (J.packet i n).bound) (J.weak i) v

theorem packet_prefix
    (hn : ∀ᶠ n in atTop, a + N n*h n = b)
    (hs : ∀ᶠ n in atTop, ∀ j, s n j ∈ Ioc (a+h n*j.val) (a+h n*j.val+h n))
    (hc : ∀ i, Continuous (β i)) (hu : ∀ i, TendstoUniformlyOn (β' i) (β i) atTop (Icc a b))
    (v : Scalar (interior A)) (τ : ℝ) :
    Tendsto (fun n => ∑ j, if s n j ≤ τ then
      ⟪recover dom (∑ i, β' i n (s n j) • z i n),recover dom v⟫_ℝ else 0) atTop
      (𝓝 (∫ t in Ioc a b ∩ Iic τ,
        ∑ i, β i t * (functional dom (J.y i) v + wallLoad tube dom (J.e i) v))) := by
  let D i := functional dom (J.y i) v + wallLoad tube dom (J.e i) v
  have hi (i : ι) : IntegrableOn (fun t => β i t * D i) (Ioc a b ∩ Iic τ) :=
    ((hc i).mul continuous_const).integrableOn_Icc.mono_set
      (inter_subset_left.trans Ioc_subset_Icc_self)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine (tendsto_finsetSum _ fun i _ => incoming_prefix dom J.mesh hn hs
    (hc i) (hu i) (J.recovered i v) τ).congr' ?_
  filter_upwards with n
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Finset.sum_ite_irrel,Finset.sum_const_zero,map_sum,sum_inner]

end SingleControl.Calibration.JointLimit
