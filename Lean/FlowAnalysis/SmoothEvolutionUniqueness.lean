module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalTrajectoryUniqueness
public import FlowAnalysis.DirectPhysicalAvailability
public import FlowAnalysis.SmoothForcedEvolution

@[expose] public section

/-!
# Uniqueness of the supplied smooth physical evolutions

These theorems remove any choice of smooth solution from the control
construction. The supplied physical equations imply uniqueness; uniqueness
is not an extra field of the standard evolution interfaces. The statement
for finite solution words also includes their exact switching values.

`ConstructedSmoothEvolution` constructs the smooth evolution interfaces
for positive viscosity, using uniqueness to identify overlapping solutions.
-/

noncomputable section

namespace FlowAnalysis.SmoothEvolutionUniqueness

open Set RealSmoothSobolev TorusSobolev TorusFourier PhysicalStress
open PhysicalControlReachability PhysicalEnergy PhysicalEnergyEvolution
open PhysicalTrajectoryUniqueness PhysicalSobolevLowering

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ

/-- Two actual physical curves with the same forcing and initial value
agree across finitely many exceptions. Continuity in H3 is needed only for
the comparison curve, and its gradient bound is a proved consequence. -/
theorem curve_eq_on_interval {ν a b : ℝ} (hν : 0 ≤ ν)
    (u v f : ℝ → SmoothField) (S : Finset ℝ)
    (hu : ContinuousOn (fun t => realize 0 (u t)) (Icc a b))
    (hv : ContinuousOn (fun t => realize 0 (v t)) (Icc a b))
    (hv3 : ContinuousOn (fun t => realize 3 (v t)) (Icc a b))
    (hdu : ∀ t ∈ Ioo a b, t ∉ S → ∀ p, divergence (u t : Plane → Plane) p = 0)
    (hdv : ∀ t ∈ Ioo a b, t ∉ S → ∀ p, divergence (v t : Plane → Plane) p = 0)
    (hequ : ∀ t ∈ Ioo a b, t ∉ S →
      HasDerivAt (fun q => realize 0 (u q)) (rhs 0 ν (u t) (f t)) t)
    (heqv : ∀ t ∈ Ioo a b, t ∉ S →
      HasDerivAt (fun q => realize 0 (v q)) (rhs 0 ν (v t) (f t)) t)
    (hstart : u a = v a) : ∀ t ∈ Icc a b, u t = v t := by
  obtain ⟨D, hD⟩ := exists_derivativeBound_of_continuous_H3 v hv3
  let e : ℝ → ℝ := fun t => ‖(realize 0 (u t)).val - (realize 0 (v t)).val‖ ^ 2
  let e' : ℝ → ℝ := fun t =>
    2 * (inner ℂ (rhs 0 ν (u t) (f t) - rhs 0 ν (v t) (f t)).val
      ((realize 0 (u t)).val - (realize 0 (v t)).val)).re
  have hc : ContinuousOn e (Icc a b) :=
    (((TorusSobolev.inclusion ((0 : ℕ) : ℝ) (by norm_num)).continuous.comp_continuousOn hu).sub
      ((TorusSobolev.inclusion ((0 : ℕ) : ℝ) (by norm_num)).continuous.comp_continuousOn hv)).norm.pow 2
  have hd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt e (e' t) t := by
    intro t ht hs
    have hu' := ((TorusSobolev.inclusion ((0 : ℕ) : ℝ) (by norm_num)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      t (hequ t ht hs)
    have hv' := ((TorusSobolev.inclusion ((0 : ℕ) : ℝ) (by norm_num)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      t (heqv t ht hs)
    exact norm_sq_hasDerivAt (hu'.sub hv')
  have hbound : ∀ t ∈ Ioo a b, t ∉ S → e' t ≤ (4 * D + 1) * e t := by
    intro t ht hs
    have h := same_force_energy_bound ν hν (u t) (v t) (f t) (hdu t ht hs) (hdv t ht hs)
    simp only [map_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by linarith [hD t ⟨ht.1.le, ht.2.le⟩]) (sq_nonneg _))
  intro t ht
  have hzero : e t = 0 := FiniteSwitchGronwall.eq_zero_of_initial_zero S ht.1
    (hc.mono (Icc_subset_Icc le_rfl ht.2))
    (fun q hq hs => hd q ⟨hq.1, lt_of_lt_of_le hq.2 ht.2⟩ hs)
    (fun q hq hs => hbound q ⟨hq.1, lt_of_lt_of_le hq.2 ht.2⟩ hs)
    (by simp [e, hstart]) (sq_nonneg _)
  have hn : ‖(realize 0 (u t)).val - (realize 0 (v t)).val‖ = 0 := by
    change ‖(realize 0 (u t)).val - (realize 0 (v t)).val‖ ^ 2 = 0 at hzero
    nlinarith [norm_nonneg ((realize 0 (u t)).val - (realize 0 (v t)).val)]
  apply realize_injective 0
  apply Subtype.ext
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- Any two inhabitants of the constant-force interface have
the same actual forward solution for every smooth solenoidal initial field. -/
theorem constant_force_data_unique {ν : ℝ} (hν : 0 ≤ ν)
    (C D : DirectPhysicalAvailability.ConstantForceData ν) (u f : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0) {t : ℝ} (ht : 0 ≤ t) :
    C.curve u f t = D.curve u f t := by
  apply curve_eq_on_interval hν (C.curve u f) (D.curve u f) (fun _ => f) ∅
    (fun q hq => (C.hasDerivAt u f hu 0 q hq.1).continuousAt.continuousWithinAt)
    (fun q hq => (D.hasDerivAt u f hu 0 q hq.1).continuousAt.continuousWithinAt)
    (fun q hq => (D.hasDerivAt u f hu 3 q hq.1).continuousAt.continuousWithinAt)
    (fun q _ _ => C.divergence u f hu q)
    (fun q _ _ => D.divergence u f hu q)
    (fun q hq _ => C.hasDerivAt u f hu 0 q hq.1.le)
    (fun q hq _ => D.hasDerivAt u f hu 0 q hq.1.le)
    (by rw [C.initial, D.initial]) t ⟨ht, le_rfl⟩

/-- The smooth time-dependent-force interface also has a uniquely
determined physical forward curve. -/
theorem smooth_forced_data_unique {ν : ℝ} (hν : 0 ≤ ν)
    (C D : SmoothForcedEvolution.Data ν) (u : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0)
    (F : CanonicalLinearizedProjection.Family) {t : ℝ} (ht : 0 ≤ t) :
    C.curve u F t = D.curve u F t := by
  apply curve_eq_on_interval hν (C.curve u F) (D.curve u F)
    (PhysicalForcedReference.field F) ∅
    (fun q hq => (C.hasDerivAt u hu F 0 q hq.1).continuousAt.continuousWithinAt)
    (fun q hq => (D.hasDerivAt u hu F 0 q hq.1).continuousAt.continuousWithinAt)
    (fun q hq => (D.hasDerivAt u hu F 3 q hq.1).continuousAt.continuousWithinAt)
    (fun q hq _ => C.divergence u hu F q hq.1.le)
    (fun q hq _ => D.divergence u hu F q hq.1.le)
    (fun q hq _ => C.hasDerivAt u hu F 0 q hq.1.le)
    (fun q hq _ => D.hasDerivAt u hu F 0 q hq.1.le)
    (by rw [C.initial, D.initial]) t ⟨ht, le_rfl⟩

/-- Every actual constant-force arc agrees with the standard smooth curve
issued from its own physical initial value, regardless of the Sobolev
order used to encode the arc. -/
theorem arc_identifies_constant_force {m : ℕ} {ν T : ℝ} (hν : 0 ≤ ν)
    (C : DirectPhysicalAvailability.ConstantForceData ν)
    {E : Submodule ℝ SmoothField} {x y : Sobolev (m : ℝ)}
    (a : PhysicalControlReachability.Arc m ν E T x y) (f : SmoothField)
    (hf : ∀ t ∈ Ioo 0 T, a.force t = f) :
    ∀ t ∈ Icc 0 T, a.state t = C.curve (a.state 0) f t := by
  let a₀ := PhysicalSobolevLowering.arc (Nat.zero_le m) a
  have hdiv := a.state_divergence 0 ⟨le_rfl, a.duration_nonneg⟩
  apply curve_eq_on_interval hν a.state (C.curve (a.state 0) f) (fun _ => f) ∅
    a₀.state_continuous
    (fun q hq => (C.hasDerivAt (a.state 0) f hdiv 0 q hq.1).continuousAt.continuousWithinAt)
    (fun q hq => (C.hasDerivAt (a.state 0) f hdiv 3 q hq.1).continuousAt.continuousWithinAt)
    (fun q hq _ => a.state_divergence q ⟨hq.1.le, hq.2.le⟩)
    (fun q _ _ => C.divergence (a.state 0) f hdiv q)
  · intro q hq _
    have h := a₀.equation q hq
    change HasDerivAt (fun s => realize 0 (a.state s)) (rhs 0 ν (a.state q) (a.force q)) q at h
    rw [hf q hq] at h
    exact h
  · exact fun q hq _ => C.hasDerivAt (a.state 0) f hdiv 0 q hq.1.le
  · exact (C.initial (a.state 0) f).symm

/-- The same identification holds for any arc whose actual force agrees
with a prescribed smooth physical forcing family. -/
theorem arc_identifies_smooth_force {m : ℕ} {ν T : ℝ} (hν : 0 ≤ ν)
    (D : SmoothForcedEvolution.Data ν)
    {E : Submodule ℝ SmoothField} {x y : Sobolev (m : ℝ)}
    (a : PhysicalControlReachability.Arc m ν E T x y)
    (F : CanonicalLinearizedProjection.Family)
    (hf : ∀ t ∈ Ioo 0 T, a.force t = PhysicalForcedReference.field F t) :
    ∀ t ∈ Icc 0 T, a.state t = D.curve (a.state 0) F t := by
  let a₀ := PhysicalSobolevLowering.arc (Nat.zero_le m) a
  have hdiv := a.state_divergence 0 ⟨le_rfl, a.duration_nonneg⟩
  apply curve_eq_on_interval hν a.state (D.curve (a.state 0) F) (PhysicalForcedReference.field F) ∅
    a₀.state_continuous
    (fun q hq => (D.hasDerivAt (a.state 0) hdiv F 0 q hq.1).continuousAt.continuousWithinAt)
    (fun q hq => (D.hasDerivAt (a.state 0) hdiv F 3 q hq.1).continuousAt.continuousWithinAt)
    (fun q hq _ => a.state_divergence q ⟨hq.1.le, hq.2.le⟩)
    (fun q hq _ => D.divergence (a.state 0) hdiv F q hq.1.le)
  · intro q hq _
    have h := a₀.equation q hq
    change HasDerivAt (fun s => realize 0 (a.state s)) (rhs 0 ν (a.state q) (a.force q)) q at h
    rw [hf q hq] at h
    exact h
  · exact fun q hq _ => D.hasDerivAt (a.state 0) hdiv F 0 q hq.1.le
  · exact (D.initial (a.state 0) F).symm

/-- Actual finite controlled words are unique for their physical force.
Only the comparison word must be constructed at order at least three. -/
theorem controlled_words_unique {m n : ℕ} (hn : 3 ≤ n) {ν T : ℝ} (hν : 0 ≤ ν)
    {E F : Submodule ℝ SmoothField} {x y : Sobolev (m : ℝ)} {x' y' : Sobolev (n : ℝ)}
    (u : PhysicalControlWords.Trajectory m ν E T x y)
    (v : PhysicalControlWords.Trajectory n ν F T x' y')
    (hstart : u.state 0 = v.state 0)
    (hf : ∀ t ∈ Ioo 0 T, t ∉ u.switches ∪ v.switches → u.force t = v.force t) :
    ∀ t ∈ Icc 0 T, u.state t = v.state t := by
  let u₀ := PhysicalSobolevLowering.trajectory (Nat.zero_le m) u
  let v₀ := PhysicalSobolevLowering.trajectory (Nat.zero_le n) v
  let v₃ := PhysicalSobolevLowering.trajectory hn v
  apply curve_eq_on_interval hν u.state v.state v.force (u.switches ∪ v.switches)
    u₀.state_continuous.continuousOn v₀.state_continuous.continuousOn
    v₃.state_continuous.continuousOn
    (fun t _ _ => u.state_divergence t) (fun t _ _ => v.state_divergence t)
  · intro t ht hs
    have h := u₀.equation t ht (fun h => hs (Finset.mem_union_left _ h))
    change HasDerivAt (fun q => realize 0 (u.state q)) (rhs 0 ν (u.state t) (u.force t)) t at h
    rw [hf t ht hs] at h
    exact h
  · intro t ht hs
    exact v₀.equation t ht (fun h => hs (Finset.mem_union_right _ h))
  · exact hstart

end FlowAnalysis.SmoothEvolutionUniqueness
