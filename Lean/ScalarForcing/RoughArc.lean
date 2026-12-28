module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.Coast

/-!
# Following the arc with the prescribed rough force

The comparison family may be discontinuous and need only have finite
range. The accuracy required of its initial data is chosen independently
of the family. The actual incoming and outgoing states are continuous
families in the closed phase space throughout the argument.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing.Insertion

open Set Filter Metric Families ForcedSpace ForcedEvolution
open FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open HigherEnergyEvolution DerivativeEnergyNorm
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {m : ℕ} {ν h : ℝ}
  {D : SmoothFreeEvolution.Data ν} {Q : ℝ → ℝ} {e : Evolution C(K,phase m)}

/-- A ball around the shifted comparison state at every parameter.
Its centre need not be continuous in the parameter. -/
def Near (x : C(K,phase m)) (A : SmoothField) (v : K → SmoothField) (δ η : ℝ) : Prop :=
  ∀ p, dist (x p).val (δ⁻¹ • realize m A + realize m (v p)) < η

/-- One arc at scale δ, with independently specified entrance and exit
radii. Time can be saved at the end of the arc for a genuine control. -/
def Step (e : Evolution C(K,phase m)) (h : ℝ) (A B : SmoothField) (v w : K → SmoothField)
    (η ε : ℝ) : Prop :=
  ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ a : ℝ, 0 ≤ a → a+δ*h ≤ e.terminalTime →
    ∀ x, Near x A v δ η → ∃ y z, PairedMesh.Shortens e a (a+δ*h) x y ∧
      e.Relates y z ∧ Near z B w δ ε

private theorem scaled_rate (m : ℕ) (B : ℝ) {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) (hd : δ ≤ 1) :
    ForcedStability.rate m ν (B/δ+1) * δ ≤ ForcedStability.rate m ν (B+1) := by
  have hc := mul_le_of_le_one_right (add_nonneg (ForcedStability.selfRate_nonneg m hν) hν.le) hd
  have hb : (B/δ+1)*δ ≤ B+1 := by rw [add_mul,div_mul_cancel₀ _ hδ.ne',one_mul]; exact add_le_add le_rfl hd
  have hbg := mul_le_mul_of_nonneg_left hb (backgroundCoefficient_nonneg m zero_le_one)
  unfold ForcedStability.rate backgroundCoefficient at *
  linarith only [hc,hbg]

/-- The free endpoint is close to every admissible smooth comparison at
the requested accuracy, using a single tolerance for all start times. -/
private theorem shifted_stability (m : ℕ) (B : ℝ) (hν : 0 < ν) {Q : ℝ → ℝ} {T : ℝ}
    (hQ : ContinuousOn Q (Icc 0 T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ {a δ : ℝ}, 0 ≤ a → 0 < δ → δ < ρ → a+δ ≤ T →
      ∀ x : Sobolev (m:ℝ), ‖x‖ < ρ →
      Real.exp (ForcedStability.rate m ν (B/δ+1)*δ) *
        (energyNorm m x ^ 2 + (Q (a+δ) - Q a)) < min (1/2) (ε^2) := by
  let C := ForcedStability.rate m ν (B+1)
  let size := fun r : ℝ => Real.exp C * ((comparisonConstant m * r)^2 + r)
  have hc : Continuous size := by unfold size; fun_prop
  have hzero : size 0 < min (1/2) (ε^2) := by
    simpa [size] using lt_min (by norm_num : (0:ℝ) < 1/2) (sq_pos_of_pos hε)
  have hn : ∀ᶠ r : ℝ in 𝓝[>] 0, size r < min (1/2) (ε^2) :=
    nhdsWithin_le_nhds (hc.continuousAt.eventually (Iio_mem_nhds hzero))
  obtain ⟨r,hr,hsize⟩ := (eventually_mem_nhdsWithin.and hn).exists
  have hr' : 0 < r := hr
  obtain ⟨s,hs,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hQ) r hr'
  refine ⟨min r (min s 1),lt_min hr' (lt_min hs zero_lt_one),?_⟩
  intro a δ ha hδ hd ht x hx
  have hs' := (hd.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hd' := (hd.le.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hq := h (a+δ) ⟨by linarith,ht⟩ a ⟨ha,by linarith⟩ (by
    rwa [Real.dist_eq, add_sub_cancel_left,abs_of_pos hδ])
  rw [Real.dist_eq] at hq
  have hx' := pow_le_pow_left₀ (energyNorm_nonneg m x) ((energyNorm_le m x).trans
    (mul_le_mul_of_nonneg_left (hx.le.trans (min_le_left _ _)) (comparisonConstant_nonneg _))) 2
  refine lt_of_le_of_lt ?_ hsize
  exact (mul_le_mul_of_nonneg_left (add_le_add hx' ((le_abs_self _).trans hq.le))
    (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (scaled_rate m B hν hδ hd')) (add_nonneg (sq_nonneg _) hr'.le))

/-- A single entrance radius works for every finite collection of affine
solutions and every labelling of the compact parameter space by them.
Only the small-time threshold is chosen after fixing the collection. -/
theorem step (hν : 0 < ν) (hm : 1 ≤ m) (H : Model e hν D Q) (hh : 0 < h)
    {Y : ℝ → SmoothField} (hY : Coast.Euler h Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ V : K → ℝ → SmoothField, (range V).Finite →
      (∀ p, Coast.Affine ν h Y (V p)) →
      Step e h (Y 0) (Y h) (fun p => V p 0) (fun p => V p h) η ε := by
  obtain ⟨B,hB,hc⟩ := Coast.coast hν hh m hm D hY
  obtain ⟨r,hr,hstab⟩ := shifted_stability m (B*h) hν H.cont (half_pos hε)
  refine ⟨r,hr,?_⟩
  intro V hfin hV
  let : Finite (range V) := hfin.to_subtype
  have hs (w : range V) : Coast.Affine ν h Y w.val := by
    obtain ⟨p,hp⟩ := w.property
    rw [← hp]
    exact hV p
  have hc' := eventually_all.mpr (fun w : range V => hc w.val (hs w) _ (half_pos hε))
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ*h < r :=
    nhdsWithin_le_nhds ((continuous_id.mul continuous_const).continuousAt.eventually
      (Iio_mem_nhds (by simpa using hr : (id (0:ℝ))*h < r)))
  filter_upwards [eventually_mem_nhdsWithin,hsmall,hc'] with δ hδ hd hcδ
  change 0 < δ at hδ
  intro a ha ht x hx
  have hΔ := mul_pos hδ hh
  obtain ⟨y,hy,hy'⟩ := H.free (B*h/(δ*h)) (by positivity) a (δ*h) ha hΔ ht x
  refine ⟨y,y,hy,H.idle y,?_⟩
  intro p
  let w := δ⁻¹ • Y 0 + V p 0
  have hw : w ∈ solenoidalFields :=
    solenoidalFields.add_mem (solenoidalFields.smul_mem _
      (hY.sol _ (left_mem_Icc.mpr hh.le))) ((hV p).sol _ (left_mem_Icc.mpr hh.le))
  have hxp : ‖(x p).val - realize m w‖ < r := by
    rw [← dist_eq_norm, show realize m w = δ⁻¹ • realize m (Y 0) + realize m (V p 0)
      by rw [show w = δ⁻¹ • Y 0 + V p 0 from rfl,map_add,map_smul]]
    exact hx p
  have hsize := hstab ha hΔ hd ht _ hxp
  have hb : ∀ t ∈ Icc (0:ℝ) (δ*h), ‖realize (m+3) (D.curve w t)‖ ≤ B*h/(δ*h)+1 := by
    intro t htime
    refine le_add_of_le_of_nonneg ((le_div_iff₀ hΔ).mpr ?_) zero_le_one
    rw [← mul_assoc,mul_comm _ δ]
    exact mul_le_mul_of_nonneg_right ((hcδ ⟨V p,mem_range_self p⟩).1 t htime) hh.le
  have hyw := hy' p w hw hb (hsize.trans_le (min_le_left _ _))
  have herr : dist (y p).val (realize m (D.curve w (δ*h))) < ε/2 := by
    rw [dist_eq_norm]
    exact (PairedReference.norm_le_energy m _ (H.real (y p)) _).trans_lt
      ((sq_lt_sq₀ (energyNorm_nonneg _ _) (half_pos hε).le).mp
        ((hyw.trans_lt hsize).trans_le (min_le_right _ _)))
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add herr (hcδ ⟨V p,mem_range_self p⟩).2).trans_eq (add_halves _))

end ControlFoundations.ScalarForcing.Insertion
