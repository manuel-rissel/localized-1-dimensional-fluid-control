module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Field
public import Mathlib.Tactic

/-!
# Disk moment for the explicit interior profile

For the calculation in Section 6.4, reflection in each vortex centre
cancels the first moment. 
The sign argument extends the seed calculation in FlowAnalysis.VortexMoments.
-/

@[expose] public section
noncomputable section
namespace Planar.Profile
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis.Cutoff ControlFoundations.RadialCutoffs
open scoped InnerProductSpace

def angular (o : Plane) (v : Plane → Plane) (x : Plane) : ℝ :=
  (x-o).1 * (v x).2 - (x-o).2 * (v x).1

private theorem on_disk {z : Plane} {R : ℝ} (hr : 0 < R)
    {u : Plane → ℝ} (h : ∀ x, R^2 ≤ sq (x-z) → u x = 0) : HasCompactSupport u := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Metric.closedBall z R)
    (isCompact_closedBall _ _)
  intro x hx
  have hx' : sq (x-z) < R^2 := lt_of_not_ge (fun he => hx (h x he))
  rw [Metric.mem_closedBall,dist_eq_norm,norm_prod_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  unfold sq at hx'
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x-z).2]) hr.le,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x-z).1]) hr.le⟩

theorem single_moment (z o : Plane) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hn : ∀ q, 0 ≤ g q) {R : ℝ} (hr : 0 < R) (hk : ∀ q, R^2 ≤ q → g q = 0)
    {s : ℝ} (hs : 0 < s) (hp : 0 < g (s^2)) :
    Integrable (angular o (atCentre g z)) ∧ 0 < ∫ x, angular o (atCentre g z) x := by
  let f := angular o (atCentre g z)
  let ρ := fun x : Plane => z+z-x
  have hsquare (x : Plane) : sq (ρ x - z) = sq (x-z) := by
    rw [show ρ x - z = -(x-z) by unfold ρ; abel]
    simp only [sq, Prod.fst_neg, Prod.snd_neg, neg_sq]
  have hsupp (x : Plane) (hx : R^2 ≤ sq (x-z)) : f x = 0 := by
    simp [f,angular,atCentre,spin,← sub_eq_add_neg,hk _ hx]
  have hf : Continuous f :=
    ((continuous_fst.sub continuous_const).mul (smooth_at hg z).continuous.snd).sub
      ((continuous_snd.sub continuous_const).mul (smooth_at hg z).continuous.fst)
  have hf' : Continuous (f ∘ ρ) := hf.comp (continuous_const.sub continuous_id)
  have k : HasCompactSupport f := on_disk hr hsupp
  have k' : HasCompactSupport (f ∘ ρ) :=
    on_disk (z := z) hr (fun x hx => hsupp (ρ x) (by rwa [hsquare]))
  have hi := hf.integrable_of_hasCompactSupport (μ := volume) k
  have hi' := hf'.integrable_of_hasCompactSupport (μ := volume) k'
  have hpairs (x : Plane) : (f + f ∘ ρ) x = 2 * g (sq (x-z)) * sq (x-z) := by
    simp only [Pi.add_apply,Function.comp_apply,f,angular,atCentre,spin,← sub_eq_add_neg,
      hsquare]
    unfold ρ sq
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
    ring
  have hx : 0 < (f + f ∘ ρ) (z + c s) := by
    rw [hpairs,add_sub_cancel_left,c_radius]
    positivity
  have hnn (x : Plane) : 0 ≤ (f + f ∘ ρ) x := by
    rw [hpairs]
    exact mul_nonneg (mul_nonneg (by norm_num) (hn _)) (by unfold sq; positivity)
  have hpos := (hf.add hf').integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume)
    (k.add k') hnn hx.ne'
  have : (volume : Measure Plane).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  have heq : (∫ x, (f ∘ ρ) x) = ∫ x, f x :=
    integral_sub_left_eq_self f volume (z+z)
  change 0 < ∫ x, f x + (f ∘ ρ) x at hpos
  rw [integral_add hi hi',heq] at hpos
  exact ⟨hi,show 0 < ∫ x, f x by linarith⟩

private theorem core_moment (z o : Plane) {b B : ℝ} (hb : 0 < b) (hB : b < B) :
    Integrable (angular o (atCentre (coreCut b B) z)) ∧
    0 < ∫ x, angular o (atCentre (coreCut b B) z) x := by
  refine single_moment z o (smooth_core hb hB) ?_ (hb.trans hB) ?_ hb ?_
  · intro q
    exact div_nonneg (theta_nonneg _) (add_nonneg (theta_nonneg _) (theta_nonneg _))
  · intro q hq
    apply χ_zero
    simpa only [Real.sqrt_sq (hb.trans hB).le] using Real.sqrt_le_sqrt hq
  · unfold coreCut
    rw [Real.sqrt_sq hb.le,χ_one hB le_rfl]
    norm_num

theorem angular_pos {a : ℝ} (ha : 0 < a) (z o : Plane) :
    0 < ∫ x, angular o (raw a z) x := by
  obtain ⟨hA,pA⟩ := core_moment z o (by linarith : 0 < 2*a) (by linarith : 2*a < 5*a/2)
  obtain ⟨hM,pM⟩ := core_moment (z+c a) o (by linarith : 0 < a/20)
    (by linarith : a/20 < a/10)
  obtain ⟨hC,pC⟩ := single_moment (z+p a) o (seedCoefficient_contDiff (a/1000))
    (seedCoefficient_nonneg _) (by positivity : 0 < a/1000)
    (fun _ h => seedCoefficient_zero h) (by positivity : 0 < a/2000)
    (seedCoefficient_pos (by nlinarith [sq_pos_of_pos ha]))
  have h (x : Plane) : angular o (raw a z) x =
      angular o (atCentre (coreCut (2*a) (5*a/2)) z) x +
      (angular o (atCentre (coreCut (a/20) (a/10)) (z+c a)) x +
        angular o (atCentre (seedCoefficient (a/1000)) (z+p a)) x) := by
    simp only [angular,raw,Prod.fst_add,Prod.snd_add]
    ring
  simp_rw [h]
  rw [integral_add hA (hM.add hC : Integrable (fun x => angular o (atCentre (coreCut (a/20) (a/10)) (z+c a)) x + angular o (atCentre (seedCoefficient (a/1000)) (z+p a)) x)),integral_add hM hC]
  exact add_pos pA (add_pos pM pC)

end Planar.Profile
