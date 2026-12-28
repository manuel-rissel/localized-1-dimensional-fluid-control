module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Approximation.TorusTargets
public import Planar.Approximation.Interval

/-! # The switch and concatenation on the physical torus -/

@[expose] public noncomputable section
namespace Planar.Approximation.Periodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations (realization)
open ControlFoundations.SobolevObservations (H forget)
open ControlFoundations.WeakGluing (join join_solution join_terminal join_left join_right)
open Planar.FiniteControls (total Reach)
open Planar.PeriodicData (Energy)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1600000

variable {ι : Type} [Fintype ι] {G : ι → C(Torus,Plane)}
  {m : ℕ} {x : L2} {f : ℝ → L2} {ν T b : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- One finite family of physical controls. The vorticities use the
coordinates described in `physical_curl`. The tolerance is measured in
the ordinary volume L² norm and the trajectories need only be given up
to the switch. -/
def Hypothesis (G : ι → C(Torus,Plane)) (m : ℕ) (ν T : ℝ) (x : L2) (f : ℝ → L2) : Prop :=
  ∀ b ∈ Ioo 0 T, ∀ γ : ℝ, 0 < γ → ∀ B : Set (Vorticity m), TestSet B →
    ∃ a ∈ Ioo 0 b, ∃ α : B → ι → ℝ → ℝ, SignalsOn T a b α ∧ ∀ w, ∃ u,
      Solution ν b x (total f G (α w)) u ∧
      ordinaryL2Norm (u b - toL2 (Momentum.constantField (M x f b)) -
        realization m (K m w.val).val) < γ

/-- The exact strict supremum, including the physical time-b mean. -/
theorem hypothesis_iff_sup : Hypothesis G m ν T x f ↔
    ∀ b ∈ Ioo 0 T, ∀ γ : ℝ, 0 < γ → ∀ B : Set (Vorticity m), TestSet B →
      ∃ a ∈ Ioo 0 b, ∃ α : B → ι → ℝ → ℝ, SignalsOn T a b α ∧
        ∃ u : B → ℝ → L2, (∀ w, Solution ν b x (total f G (α w)) (u w)) ∧
          (⨆ w, ENNReal.ofReal (ordinaryL2Norm (u w b - toL2 (Momentum.constantField (M x f b)) -
            realization m (K m w.val).val))) < ENNReal.ofReal γ := by
  have he (b : ℝ) (B : Set (Vorticity m)) :=
    uniform_tolerance_iff (T := T) (b := b) (Q := B) (ι := ι)
      (fun _ α w u => Solution ν b x (total f G (α w)) u)
      (fun w u => ordinaryL2Norm (u b - toL2 (Momentum.constantField (M x f b)) -
        realization m (K m w.val).val))
  exact ⟨fun h b hb γ hγ B hB => (he b B).mp (fun η hη => h b hb η hη B hB) γ hγ,
    fun h b hb γ hγ B hB => (he b B).mpr (fun η hη => h b hb η hη B hB) γ hγ⟩

/-- A closed support window ending at b is allowed. It need not be
compactly contained in (0,b). -/
def before (G : ι → C(Torus,Plane)) (ν T : ℝ) (x : L2) (f : ℝ → L2) (b : ℝ) :
    Set Energy :=
  {v | ∃ α : ι → ℝ → ℝ, FiniteControls.Signals T α ∧
    (∀ i, tsupport (α i) ⊆ Iic b) ∧
    ∃ u, Solution ν b x (total f G α) u ∧ u b = v.val}

theorem controlled_map (hν : 0 < ν) (hb : b ∈ Ioo 0 T)
    (hx : Velocity x) (hf : MemL2Hs 0 T f) (hr : ∀ᵐ t ∂τ, IsReal (f t))
    {B : Type} [MetricSpace B] {a : ℝ} {α : B → ι → ℝ → ℝ}
    (ha : 0 < a) (hα : Signals a b α) (G : ι → C(Torus,Plane)) :
    ∃ A : C(B,Energy), ∀ p u, Solution ν b x (total f G (α p)) u → (A p).val = u b := by
  have hd (p : B) : Extras.TorusData.Data 1 b x (total f G (α p)) := by
    obtain ⟨h,h'⟩ := FiniteControls.energy_total hf hr G (hα.admissible ha hb.2 p)
    have hμ := Measure.restrict_mono_set (volume : Measure ℝ) (show Icc (0:ℝ) b ⊆ Icc 0 T from Icc_subset_Icc_right
      hb.2.le)
    exact ⟨hx,⟨h.1.mono_measure hμ,h.2.1.filter_mono (ae_mono hμ),
      h.2.2.mono_measure hμ⟩,h'.filter_mono (ae_mono hμ)⟩
  let W (i : ι) : H 0 :=
    ⟨toL2 (G i),(SobolevNorm.memHs_iff_subspace 0 _).mp (SobolevNorm.memHs_zero _)⟩
  let η (p : B) (t : ℝ) : H (1-1) := ∑ i, α p i t • W i
  have hc : Continuous (fun z : B × ℝ => η z.1 z.2) :=
    continuous_finsetSum _ fun i _ => (hα.value i).smul continuous_const
  have he : (fun p => total f G (α p)) = PeriodicData.total (m := 1) f η := by
    funext p t
    rw [PeriodicData.total,show η p t = ∑ i, α p i t • W i by rfl,map_sum]
    simp only [map_smul]
    rfl
  have hj : PeriodicData.ContinuousForce 1 b (fun p => total f G (α p)) := by
    rw [he]
    exact PeriodicData.continuous_total (m := 1) f hc
  obtain ⟨A,hA⟩ := PeriodicData.endpoint (x := fun _ : B => x)
    (F := fun p => total f G (α p)) le_rfl le_rfl hν hb.1 le_rfl hd continuous_const hj
  have he' : Continuous (fun p => (A p).val.val) :=
    (forget 1).continuous.comp (continuous_subtype_val.comp A.continuous)
  exact ⟨⟨fun p => ⟨_,(A p).property⟩,he'.subtype_mk _⟩,fun p => (hA p).2⟩

theorem uniform_of_approximation (hν : 0 < ν)
    (hx : Velocity x) (hf : MemL2Hs 0 T f) (hr : ∀ᵐ t ∂τ, IsReal (f t))
    (hu : Hypothesis G m ν T x f) :
    Uniform T (comparison m x f) (before G ν T x f) := by
  intro b hb B hB γ hγ
  obtain ⟨a,ha,α,hα₀,h⟩ := hu b hb _ (mul_pos period_pos hγ) B hB
  have hα := hα₀.extend ha.1 hb.2
  obtain ⟨A,hA⟩ := controlled_map hν hb hx hf hr ha.1 hα G
  refine ⟨A,fun p => ?_⟩
  obtain ⟨u,hs,he⟩ := h p
  refine ⟨⟨α p,hα.admissible ha.1 hb.2 p,
    fun i => (hα.support p i).trans Icc_subset_Iic_self,u,hs,(hA p u hs).symm⟩,?_⟩
  change dist (A p).val (comparison m x f b p.val).val < γ
  rw [dist_eq_norm,hA p u hs,comparison_value,← sub_sub]
  exact (mul_lt_mul_iff_right₀ period_pos).mp he

/-- The force obtained by concatenation equals the total physical force,
with the same coefficients. In particular there is no second control
near the terminal time. -/
theorem continue_run (hb : b ∈ Ioo 0 T) {v : Energy} (hv : v ∈ before G ν T x f b)
    {u : ℝ → L2} (hu : Solution ν (T-b) v.val (fun r => f (b+r)) u) :
    Reach G ν f 0 T x (u (T-b)) := by
  obtain ⟨α,hα,hs,w,hw,he⟩ := hv
  rw [← he] at hu
  have hd := sub_pos.mpr hb.2
  have hj := join_solution hb.1 hd hw hu
  have hj' : join b (total f G α) (fun t => f (b+t)) = total f G α := by
    funext t
    rcases le_or_gt t b with ht|ht
    · exact join_left _ _ ht
    have hz (i : ι) : α i t = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => ht.not_ge (hs i h))
    rw [join_right _ _ ht,add_sub_cancel]
    simp [total,hz]
  have ht := join_terminal b (T-b) hd w u
  rw [hj',add_sub_cancel] at hj
  rw [add_sub_cancel] at ht
  simp only [Reach,sub_zero,zero_add]
  exact ⟨α,hα,_,hj,ht⟩

end Planar.Approximation.Periodic
