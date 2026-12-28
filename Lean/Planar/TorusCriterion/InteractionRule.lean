module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusCriterion.Closure

/-! # Stationary Euler evolution and the interaction rule -/

@[expose] public noncomputable section
namespace Planar.TorusCriterion
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 220000

variable {A : Submodule ℝ H1} {u : SmoothField} {s : ℝ} {x y : H1}

open CoreTransportSobolev (projectedMixed)
open LinearizedVorticityOperator (mixed)
open AdjointScalar (curl)

private theorem reverse_linear {W : ℝ → SmoothField}
    (hw : Linearized (fun _ => u) 0 s W) :
    Linearized (fun _ => -u) 0 s (fun t => W (s-t)) := by
  have hr {t : ℝ} (ht : t ∈ Icc 0 s) : s-t ∈ Icc (0:ℝ) s :=
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  refine ⟨fun _ ht => hw.sol _ (hr ht),?_⟩
  intro n t ht
  have hd := (hw.deriv n _ (hr ht)).scomp t ((hasDerivAt_id' t).const_sub s)
  have hm := AdjointEvolution.mixed_smul n u (W (s-t)) (-1)
  rw [show (-1 : ℝ) • u = -u from neg_one_smul ℝ u,neg_one_smul] at hm
  rw [hm]
  rw [neg_one_smul] at hd
  exact hd

private theorem smooth_swap :
    ∀ p ∈ smoothPairs (fun _ => u) 0 s, Prod.swap p ∈ smoothPairs (fun _ => -u) 0 s := by
  rintro _ ⟨W,hw,h0,he,rfl⟩
  refine ⟨_,reverse_linear hw,?_,?_,?_⟩
  · rwa [sub_zero]
  · rwa [sub_self]
  · rw [sub_zero,sub_self]
    rfl

private theorem swap_graph {E : Type*} [TopologicalSpace E] {P Q : Set (E × E)}
    (h : ∀ p ∈ P, Prod.swap p ∈ Q) {x y : E} (hp : (x,y) ∈ closure P) :
    (y,x) ∈ closure Q :=
  closure_minimal (s := P) (t := Prod.swap ⁻¹' closure Q)
    (fun p hh => subset_closure (h p hh)) (isClosed_closure.preimage continuous_swap) hp

theorem reverse_stationary (h : propagates (fun _ => u) 0 s x y) :
    propagates (fun _ => -u) 0 s y x :=
  swap_graph (smooth_swap (u := u) (s := s)) h

theorem stationary_invariant (hr : Returns A)
    (hu : u ∈ solenoidalFields) (hz : physicalMean u = 0)
    (ha : realize 1 u ∈ A) (hb : realize 1 (B u) ∈ A)
    (hs : 0 < s) (hp : propagates (fun _ => u) 0 s x y) : x ∈ A ↔ y ∈ A := by
  refine ⟨hr s hs _ _ (B_sol u) (B_mean hu) (stationary u hu s)
    (fun _ _ => hz) ha ha hb 0 (left_mem_Icc.mpr hs.le) x y hp,?_⟩
  have hu' := solenoidalFields.neg_mem hu
  have ha' : realize 1 (-u) ∈ A := by rw [map_neg]; exact A.neg_mem ha
  have hz' : physicalMean (-u : SmoothField) = 0 := by
    change (∫ p in Periodization.cell 1, -u.val p) = 0
    rw [integral_neg,show (∫ p in Periodization.cell 1, u.val p) = 0 from hz,neg_zero]
  have hb' : realize 1 (B (-u)) ∈ A := by
    have he : PhysicalQuadratic.selfConvection 1 ((-1 : ℝ) • u : SmoothField) (smooth _) (periodic _) =
        (-1 : ℝ)^2 • PhysicalQuadratic.selfConvection 1 u (smooth _) (periodic _) :=
      PhysicalQuadratic.selfConvection_smul 1 u (smooth _) (periodic _) (-1)
    rw [show (-1 : ℝ) • u = -u from neg_one_smul ℝ u,neg_sq,one_pow,one_smul] at he
    rwa [realize_B,he,← realize_B]
  exact hr s hs _ _ (B_sol _) (B_mean hu') (stationary _ hu' s)
    (fun _ _ => hz') ha' ha' hb' 0 (left_mem_Icc.mpr hs.le) y x (reverse_stationary hp)

/-- The steady interaction rule on the torus. The stationary flow on the full phase
preserves the subspace in both directions. On smooth fields its
infinitesimal action gives the projected interaction. -/
theorem steady_interaction_rule (hc : IsClosed (A : Set H1)) (hr : Returns A)
    (hA : A ≤ (strong 1).topologicalClosure) (hu : u ∈ solenoidalFields)
    (ha : realize 1 u ∈ A) (hb : realize 1 (B u) ∈ A) :
    (∀ s : ℝ, 0 < s → ∀ y : H1, y ∈ A ↔ ∃ x ∈ A, propagates (fun _ => u) 0 s x y) ∧
    ∀ v : SmoothField, v ∈ solenoidalFields → realize 1 v ∈ A →
      realize 1 (mixed u v) ∈ A := by
  have hz (v : SmoothField) (hv : realize 1 v ∈ A) : physicalMean v = 0 := by
    open PhysicalMeanZeroDensity in
      rw [← meanPlane_realize 1 v]
      apply closure_minimal (s := (strong 1 : Set H1)) (t := {z | meanPlane 1 z = 0}) _
        (isClosed_eq (meanPlane_continuous 1) continuous_const) (hA hv)
      intro z hz
      obtain ⟨v,_,hm,rfl⟩ := (mem_strong_iff 1 _).mp hz
      exact (meanPlane_realize 1 v).trans hm
  constructor
  · intro t ht v
    constructor
    · intro hv
      have hd := driven (B_sol (-u)) (stationary _ (solenoidalFields.neg_mem hu) t)
      obtain ⟨w,hw,_⟩ := linearized_evolution hd (left_mem_Icc.mpr ht.le) v (hA hv)
      have hw' := reverse_stationary hw
      rw [neg_neg] at hw'
      exact ⟨_,(stationary_invariant hr hu (hz _ ha) ha hb ht hw').mpr hv,hw'⟩
    · rintro ⟨w,hw,hp⟩
      exact (stationary_invariant hr hu (hz _ ha) ha hb ht hp).mp hw
  · intro v hv hav
    rw [LinearizedVorticityOperator.realize_mixed]
    exact mixed_of_returns hc hr hz u v hu hv (by rwa [← realize_B]) ha hav

end Planar.TorusCriterion
