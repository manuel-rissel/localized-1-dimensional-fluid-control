module

public import SingleControl.PulseTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Existence of the classical scalar pulse cell

The displacement is the primitive of the prescribed drift. A Volterra
equation determines a continuous density for the heat potential with
this moving wall. Its integral and its first normal and time derivatives
give the three fields in the definition of the cell.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse
open Set MeasureTheory Filter Topology Real

namespace Heat

def extend (H : ℝ → ℝ → ℝ) (t z : ℝ) : ℝ :=
  H (projIcc 0 1 zero_le_one t) (max z 0)

lemma extend_eq (H : ℝ → ℝ → ℝ) {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    extend H t z = H t z := by
  simp only [extend,projIcc_of_mem zero_le_one ht,max_eq_left hz]

lemma cont_extend {H : ℝ → ℝ → ℝ} (hc : ContinuousOn (Function.uncurry H) slab) :
    Continuous (Function.uncurry (extend H)) := by
  let f : ℝ × ℝ → ℝ × ℝ := fun x =>
    ((projIcc 0 1 zero_le_one x.1 : ℝ),max x.2 0)
  have hf : Continuous f :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      (continuous_snd.max continuous_const)
  exact hc.comp_continuous hf (fun x => ⟨(projIcc 0 1 zero_le_one x.1).2,le_max_right _ _⟩)

namespace Drift
variable (P : Drift) {g b : ℝ → ℝ} {r : ℝ}

lemma time (hg : Continuous g) {t z : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hz : 0 ≤ z) :
    HasDerivAt (fun v => extend (layer P.R g) v z) (extend (layer P.T g) t z) t := by
  let f := fun v => extend (layer P.T g) v z
  have hc : Continuous f :=
    (cont_extend (P.kernelT.contLayer hg)).comp (continuous_id.prodMk continuous_const)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with v hv
  have hv' := Ioo_subset_Icc_self hv
  rw [extend_eq _ hv' hz, P.time_integral hg hz hv']
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le hv.1.le]
  exact fun s hs => (extend_eq _ ⟨hs.1,hs.2.trans hv.2.le⟩ hz).symm

/-- Construct a cell from its density, with total continuous extensions. -/
def cell (ha : ∀ t, P.a t = r * b t) (hg : Continuous g)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, layer P.R g t 0 = b t) : Cell b r where
  H := extend (layer P.R g)
  Hz := extend (layer P.Z g)
  Ht := extend (layer P.T g)
  cont := cont_extend (P.kernelR.contLayer hg)
  contZ := cont_extend (P.kernelZ.contLayer hg)
  contT := cont_extend (P.kernelT.contLayer hg)
  init z hz := by rw [extend_eq _ ⟨le_rfl,zero_le_one⟩ hz,layer,intervalIntegral.integral_same]
  wall t ht := by rw [extend_eq _ ht le_rfl,hw t ht]
  space t ht z hz := by
    rw [extend_eq _ ht hz.le]
    refine (P.space hg hz ht).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz] with y hy
    exact extend_eq _ ht (le_of_lt hy)
  pde t ht z hz := by
    rw [extend_eq _ ht hz.le,extend_eq _ ht hz.le,← ha]
    refine (P.pde hg hz ht).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz] with y hy
    exact extend_eq _ ht (le_of_lt hy)
  time t ht z hz := P.time hg ht hz.le
  C := P.N * ∫ s in Ioc (0:ℝ) 1, ‖g s‖
  nonneg := mul_nonneg P.nonnegN (integral_nonneg fun _ => norm_nonneg _)
  decay t ht z hz := by
    rw [extend_eq _ ht hz,extend_eq _ ht hz]
    exact ⟨P.kernelR.decay hg ht hz,P.kernelZ.decay hg ht hz⟩

end Drift
end Heat

/-- Construct a classical solution for every drift parameter. No cancellation
of the pulse integral is needed for existence. -/
theorem Cell.exists {b : ℝ → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hs : tsupport b ⊆ Ioo 0 1) (r : ℝ) : Nonempty (Cell b r) := by
  obtain ⟨hd,hd'⟩ := contDiff_infty_iff_deriv.mp hb
  have h0 : (0:ℝ) ∉ tsupport b := fun h => (lt_irrefl _) (hs h).1
  have hz : b 0 = 0 := by
    by_contra h
    exact h0 (subset_tsupport b h)
  have hz' : deriv b 0 = 0 := by
    by_contra h
    exact h0 (tsupport_deriv_subset (subset_tsupport (deriv b) h))
  have hz'' : deriv (deriv b) 0 = 0 := by
    by_contra h
    exact h0 (tsupport_deriv_subset (tsupport_deriv_subset (subset_tsupport _ h)))
  let a := fun t => r * b t
  let d := fun t => r * deriv b t
  have ha : Continuous a := continuous_const.mul hb.continuous
  have hc : Continuous d := continuous_const.mul hd'.continuous
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    ha.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  let P : Heat.Drift := {
    p := primitive a
    a := a
    d := d
    dp := fun t => intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt
    da := fun t => (hd t).hasDerivAt.const_mul r
    cd := hc
    A := max A D
    nn := (norm_nonneg _).trans ((hA 0 ⟨by norm_num,zero_le_one⟩).trans (le_max_left _ _))
    ba := fun t ht => by simpa using (hA t ht).trans (le_max_left A D)
    bd := fun t ht => by simpa using (hD t ht).trans (le_max_right A D)
  }
  obtain ⟨g,hg,hw⟩ := P.density hb hz hz' hz''
  exact ⟨P.cell (fun _ => rfl) hg hw⟩

/-- A single family over the entire real parameter axis. -/
def Shape.cells {b : ℝ → ℝ} (hb : Shape b) (r : ℝ) : Cell b r :=
  Classical.choice (Cell.exists hb.smooth hb.support r)

end SingleControl.Pulse
