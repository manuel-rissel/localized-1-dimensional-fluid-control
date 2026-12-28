module
public import SingleControl.PeriodicQuantitativeTransfer
public import SingleControl.PeriodicBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Quantitative stability of weak periodic solutions on bounded sets -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicQuantitative
open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev
open PhysicalForcedReference PhysicalSobolevLowering
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {j m : ℕ} {l ν μ L T a b B : ℝ}

open ControlFoundations ControlFoundations.Registry ControlFoundations.EnergyApproximation
open ControlFoundations.SobolevObservations (H forget)
open Planar.Extras.TorusData Planar.PeriodicData TorusEvolution
variable {k : ℕ} {x y : L2} {u v f g : ℝ → L2}

/-- Uniformly bounded physical data with the order k used at the initial
time and the order j-1 of the total load. -/
structure Bounded (j k : ℕ) (T M : ℝ) (x : L2) (f : ℝ → L2) : Prop where
  data : Data j T x f
  regular : MemHs k x
  initial : point k x ≤ M
  load : integralSq (j-1) 0 T f ≤ M

/-- The two estimates on the closed interval, in physical volume norms. -/
def energySq (j : ℕ) (b T : ℝ) (u : ℝ → L2) :=
  (⨆ t : Icc b T, hsNorm j (u t)^2) + ∫ t in Icc b T, hsNorm (j+1) (u t)^2

private theorem energy_le {M : ℝ} (hb : b ≤ T)
    (h : ∀ t ∈ Icc b T, point j (u t) + integralSq (j+1) b T u ≤ M) :
    energySq j b T u ≤ M := by
  let : Nonempty (Icc b T) := ⟨⟨b,left_mem_Icc.mpr hb⟩⟩
  exact le_sub_iff_add_le.mp (ciSup_le fun t => le_sub_iff_add_le.mpr (h t t.property))

variable {M : ℝ}

theorem Bounded.samples (h : Bounded j k T M x f)
    (hν : 0 < ν) (hT : 0 < T) (hb : b ∈ Icc 0 T) (hk : 0 < b ∨ k = j)
    {U : ℝ → WeakTorus.V1} (hu : PeriodicBalance.Equation ν T x f u U) :
    ∃ w : ℕ → Model ν T, Sample j k b x f u w ∧
      ∀ᶠ n in atTop, admissible j k (M+1) (w n) := by
  obtain ⟨w,hw⟩ := approximate hν hT hb hk h.regular h.data
    (hu.solution hT (memLp_data h.data.2.1))
  exact ⟨w,hw,hw.bounded h.initial h.load⟩

/-- Quantitative propagation and two-solution comparison. Take b = 0 and
k = j for Hʲ initial data. At a positive delay b take k = 0 for L² initial
data. Error is the sum of squared differences in the initial Hᵏ norm, in
L² of Hʲ⁻¹ for the forces, and in viscosity. Both constants are chosen
before any of these data. -/
theorem stability (j k : ℕ) (hl : 0 < l) (hL : 0 < L) (hT : 0 < T) (hb : b ∈ Icc 0 T)
    (hk : (b = 0 ∧ k = j) ∨ (0 < b ∧ k = 0)) (M : ℝ) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      ∀ {ν : ℝ}, ν ∈ Icc l L → ∀ {x f u U}, Bounded j k T M x f →
        PeriodicBalance.Equation ν T x f u U →
        StrongOn j b T u ∧ energySq j b T u ≤ B ∧
          ∀ {μ : ℝ}, μ ∈ Icc l L → ∀ {y g v V}, Bounded j k T M y g →
            PeriodicBalance.Equation μ T y g v V →
              energySq j b T (fun t => u t - v t) ≤ C * error j k T ν μ x y f g := by
  have hp := sq_pos_of_pos period_pos
  obtain ⟨⟨A,hA,h⟩,⟨K,hK,hc⟩⟩ := smooth_bounds j k (div_pos hl hp) (div_pos hL hp)
    hb hk (M+1)
  have h₀ := scale_pos
  refine ⟨2 * factor * A,2 * factor * K,by positivity,by positivity,?_⟩
  have hs : 0 < b ∨ k = j := hk.elim (fun he => .inr he.2) (fun he => .inl he.1)
  intro ν hν x f u U hx hu
  obtain ⟨w,hw,hw'⟩ := hx.samples (hl.trans_le hν.1) hT hb hs hu
  refine ⟨hw.strong,energy_le hb.2 (fun t ht => ?_),?_⟩
  · apply le_of_tendsto ((hw.usq ht).add (hw.gsq hb.1))
    filter_upwards [hw'] with n hn
    exact sample_bound (w n) (h (in_range hν) (w n) hn) ht
  intro μ hμ y g v V hy hv
  obtain ⟨z,hz,hz'⟩ := hy.samples (hl.trans_le hμ.1) hT hb hs hv
  refine energy_le hb.2 fun t ht => ?_
  apply le_of_tendsto_of_tendsto (hw.compare hz hb.1 ht)
    ((hw.error hz).const_mul (2 * factor * K))
  filter_upwards [hw',hz'] with n hn hm
  exact sample_comparison hc hν hμ (w n) (z n) hn hm ht

end SingleControl.PeriodicQuantitative
