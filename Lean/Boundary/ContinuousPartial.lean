module
public import Boundary.Change
public import PDE.Spaces.Sobolev.Approximation.Mollification.WeakDerivatives
public import PDE.Spaces.Sobolev.Approximation.Mollification.Congruence
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Continuous representatives of a first weak partial derivative

On a short coordinate segment the mollifier samples only the given open
set. The differentiated convolutions therefore converge locally uniformly
to the continuous representative of the weak derivative. This identifies
the ordinary derivative on every such segment.
-/
@[expose] public section
noncomputable section
namespace LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.Approximation MeasureTheory Set Filter Metric
open scoped Topology

theorem continuous_partial {V : Set Vec} (ho : IsOpen V) {f g : Vec → ℝ}
    (hf : Continuous f) (hg : Continuous g) {i : Fin 2}
    (h : HasWeakDerivativeOn V [i] f g) (x : Vec) (hx : x ∈ V) :
    HasDerivAt (fun t : ℝ => f (x + t • unit i)) (g x) 0 := by
  let μ := standardMollifier 2
  obtain ⟨R,hR⟩ := μ.compactSupport.isCompact.isBounded.subset_closedBall (0 : Vec)
  let ε : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := Nat.one_div_pos_of_nat
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  let γ := fun t : ℝ => x + t • unit i
  have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ' (t : ℝ) : HasDerivAt γ (unit i) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (unit i)).const_add x
  let I := γ ⁻¹' ball x (r/2)
  have hI : IsOpen I := isOpen_ball.preimage hγ
  have hi : (0:ℝ) ∈ I := by
    change γ 0 ∈ ball x (r/2)
    simpa [γ] using (show 0 < r/2 from half_pos hr)
  have hlim : Tendsto (fun n => ε n * R) atTop (𝓝 0) := by simpa using he.mul_const R
  have hsmall : ∀ᶠ n in atTop, ∀ t ∈ I, closedBall (γ t) (ε n * R) ⊆ V := by
    filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hr))] with n hn
    intro t ht y hy
    have ht' : dist (γ t) x < r/2 := mem_ball.mp ht
    apply hb
    exact mem_ball.mpr ((dist_triangle _ (γ t) _).trans_lt (by
      linarith [mem_closedBall.mp hy]))
  have hlocal (F : Vec → ℝ) (n : ℕ) (t : ℝ) (hs : closedBall (γ t) (ε n * R) ⊆ V) :
      mollify μ (ε n) (V.indicator F) (γ t) = mollify μ (ε n) F (γ t) := by
    refine mollify_eq_of_ae_on μ (hε n) hR ho.measurableSet ?_ hs
    filter_upwards [ae_restrict_mem ho.measurableSet] with y hy using indicator_of_mem hy _
  let F := fun n => mollify μ (ε n) (V.indicator f) ∘ γ
  let G := fun n => mollify μ (ε n) g ∘ γ
  have hd : ∀ᶠ n in atTop, ∀ t ∈ I, HasDerivAt (F n) (G n t) t := by
    filter_upwards [hsmall] with n hn
    intro t ht
    have hfi := hf.locallyIntegrable (μ := volume) |>.indicator ho.measurableSet
    have hfm := mollify_contDiff_of_pos μ (hε n) (V.indicator f) hfi
    have hm := iteratedPartialDeriv_mollify_indicator_eq_mollify_indicator_of_hasWeakDerivativeOn
      μ (hε n) hR (by simp : [i] ≠ []) hfi h (γ t) (hn t ht)
    exact (((hfm.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hγ' t))).congr_deriv
      (hm.trans (hlocal g n t (hn t ht)))
  have hpt (t : ℝ) (ht : t ∈ I) : Tendsto (fun n => F n t) atTop (𝓝 ((f ∘ γ) t)) := by
    refine (mollify_tendsto_of_continuous μ hf ε hε he (γ t)).congr' ?_
    filter_upwards [hsmall] with n hn using (hlocal f n t (hn t ht)).symm
  have hu : TendstoLocallyUniformlyOn G (g ∘ γ) atTop I :=
    ((mollifyVector_tendstoLocallyUniformly_of_continuous μ hg ε hε he).comp γ
      hγ).tendstoLocallyUniformlyOn
  simpa only [Function.comp_def,γ,zero_smul,add_zero] using
    hasDerivAt_of_tendstoLocallyUniformlyOn hI hu hd hpt hi

end LocalizedBoundary.Spatial
