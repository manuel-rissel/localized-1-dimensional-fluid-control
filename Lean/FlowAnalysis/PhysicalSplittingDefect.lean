module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalDriftLipschitz
public import FlowAnalysis.PhysicalFreeBounds

@[expose] public section

/-!
# Quadratic local splitting defect from actual physical equations

For a fixed smooth forced reference, freely evolve its initial value for
one short step and then insert the left-endpoint physical forcing value.
The error is O(step^2). The free high bound comes from the actual equation
and initial norm; the reference high norms and forcing Lipschitz bound are
fixed-data quantities. No local defect, splitting convergence, or bound on
an unknown evolving free trajectory is assumed.
-/

noncomputable section

namespace FlowAnalysis.PhysicalSplittingDefect

open Set RealSmoothSobolev TorusSobolev PhysicalStress
open PhysicalDriftLipschitz PhysicalFreeBounds PhysicalPulseBounds
open DirectActuatorPulse

abbrev Plane := ℝ × ℝ

def stepThreshold (m : ℕ) (M : ℝ) : ℝ := threshold (m + 4) (0 : SmoothField) M

def freeBound (m : ℕ) (M : ℝ) : ℝ := highBound (m + 4) (0 : SmoothField) M

def defectConstant (m : ℕ) (ν M F L : ℝ) : ℝ :=
  lipschitzConstant m ν (max M (freeBound m M)) *
    (residualConstant (m + 2) ν (freeBound m M) +
      (residualConstant (m + 2) ν M + F)) + L

theorem stepThreshold_pos (m : ℕ) (M : ℝ) : 0 < stepThreshold m M :=
  threshold_pos (m + 4) 0 M

theorem freeBound_nonneg (m : ℕ) (M : ℝ) : 0 ≤ freeBound m M :=
  highBound_nonneg (m + 4) 0 M

theorem defectConstant_nonneg (m : ℕ) {ν M F L : ℝ}
    (hν : 0 ≤ ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hL : 0 ≤ L) :
    0 ≤ defectConstant m ν M F L := by
  have hB := freeBound_nonneg m M
  have hK := lipschitzConstant_nonneg m hν (hM.trans (le_max_left M (freeBound m M)))
  have hR := residualConstant_nonneg (m + 2) hν hM
  have hS := residualConstant_nonneg (m + 2) hν hB
  unfold defectConstant
  positivity

/-- Elementary time displacement bound, using the actual Banach-space
derivative on a closed forward interval. -/
theorem norm_displacement_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x xd : ℝ → X} {Δ K : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) Δ, HasDerivAt x (xd s) s)
    (hb : ∀ s ∈ Icc (0 : ℝ) Δ, ‖xd s‖ ≤ K) :
    ∀ s ∈ Icc (0 : ℝ) Δ, ‖x s - x 0‖ ≤ K * s := by
  intro s hs
  simpa only [sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht => (hd t ht).hasDerivWithinAt)
      (fun t ht => hb t ⟨ht.1, ht.2.le⟩) s hs

/-- The actual physical left-endpoint splitting has a quadratic local
defect. The fixed reference is supplied through its genuine equations and
fixed high norms; the unknown free evolution's high norm is derived. -/
theorem local_defect_le {ν : ℝ} (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (hν : 0 ≤ ν) {M F L Δ : ℝ} (hM : 0 ≤ M) (hF : 0 ≤ F) (hL : 0 ≤ L)
    (hΔ : 0 < Δ) (hsmall : Δ ≤ stepThreshold m M)
    (v f : ℝ → SmoothField)
    (hv₀ : ∀ p, divergence (v 0 : Plane → Plane) p = 0)
    (hvm : ∀ s ∈ Icc (0 : ℝ) Δ,
      HasDerivAt (fun r => realize m (v r))
        (PhysicalControlReachability.rhs m ν (v s) (f s)) s)
    (hvhigh : ∀ s ∈ Icc (0 : ℝ) Δ,
      HasDerivAt (fun r => realize (m + 2) (v r))
        (PhysicalControlReachability.rhs (m + 2) ν (v s) (f s)) s)
    (hvbound : ∀ s ∈ Icc (0 : ℝ) Δ, ‖realize (m + 4) (v s)‖ ≤ M)
    (hfbound : ∀ s ∈ Icc (0 : ℝ) Δ, ‖realize (m + 2) (f s)‖ ≤ F)
    (hflip : ∀ s ∈ Icc (0 : ℝ) Δ,
      ‖realize m (f s) - realize m (f 0)‖ ≤ L * s) :
    ‖realize m (D.curve (v 0) Δ) + Δ • projected m (f 0) - realize m (v Δ)‖ ≤
      defectConstant m ν M F L * Δ ^ 2 := by
  let u : ℝ → SmoothField := D.curve (v 0)
  let B : ℝ := freeBound m M
  let K : ℝ := lipschitzConstant m ν (max M B)
  let U : ℝ := residualConstant (m + 2) ν B
  let V : ℝ := residualConstant (m + 2) ν M + F
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) Δ := ⟨le_rfl, hΔ.le⟩
  have hu₀ : u 0 = v 0 := D.initial _
  have hB : 0 ≤ B := freeBound_nonneg m M
  have hK : 0 ≤ K := lipschitzConstant_nonneg m hν (hM.trans (le_max_left _ _))
  have hU : 0 ≤ U := residualConstant_nonneg (m + 2) hν hB
  have hV : 0 ≤ V := add_nonneg (residualConstant_nonneg (m + 2) hν hM) hF
  have hhigh : ∀ s ∈ Icc (0 : ℝ) Δ, ‖realize (m + 4) (u s)‖ ≤ B :=
    PhysicalFreeBounds.high_norm_le D (m + 4) (by omega) hν hM hΔ hsmall
      (v 0) hv₀ (hvbound 0 hz)
  have hdu : ∀ s ∈ Icc (0 : ℝ) Δ,
      ‖SmoothFreeEvolution.rhs (m + 2) ν (u s)‖ ≤ U := by
    intro s hs
    apply rhs_norm_le (m + 2) hν
    simpa only [Nat.add_assoc] using hhigh s hs
  have hdv : ∀ s ∈ Icc (0 : ℝ) Δ,
      ‖PhysicalControlReachability.rhs (m + 2) ν (v s) (f s)‖ ≤ V := by
    intro s hs
    rw [forced_rhs_eq]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · apply rhs_norm_le (m + 2) hν
      simpa only [Nat.add_assoc] using hvbound s hs
    · exact (projection_norm_le _ _).trans (hfbound s hs)
  have hmoveu : ∀ s ∈ Icc (0 : ℝ) Δ,
      ‖realize (m + 2) (u s) - realize (m + 2) (u 0)‖ ≤ U * s :=
    norm_displacement_le (fun s hs => D.hasDerivAt (v 0) hv₀ (m + 2) s hs.1) hdu
  have hmovev : ∀ s ∈ Icc (0 : ℝ) Δ,
      ‖realize (m + 2) (v s) - realize (m + 2) (v 0)‖ ≤ V * s :=
    norm_displacement_le hvhigh hdv
  have hdiff : ∀ s ∈ Icc (0 : ℝ) Δ,
      ‖realize (m + 2) (u s - v s)‖ ≤ (U + V) * s := by
    intro s hs
    calc
      _ = ‖(realize (m + 2) (u s) - realize (m + 2) (u 0)) -
          (realize (m + 2) (v s) - realize (m + 2) (v 0))‖ := by
        rw [map_sub, hu₀]
        congr 1
        abel
      _ ≤ ‖realize (m + 2) (u s) - realize (m + 2) (u 0)‖ +
          ‖realize (m + 2) (v s) - realize (m + 2) (v 0)‖ := norm_sub_le _ _
      _ ≤ U * s + V * s := add_le_add (hmoveu s hs) (hmovev s hs)
      _ = _ := by ring
  have hdrift : ∀ s ∈ Icc (0 : ℝ) Δ,
      ‖SmoothFreeEvolution.rhs m ν (u s) - SmoothFreeEvolution.rhs m ν (v s)‖ ≤
        K * (U + V) * s := by
    intro s hs
    have hbU : ‖realize (m + 2) (u s)‖ ≤ max M B :=
      ((realize_norm_mono (by omega) (u s)).trans (hhigh s hs)).trans (le_max_right _ _)
    have hbV : ‖realize (m + 2) (v s)‖ ≤ max M B :=
      ((realize_norm_mono (by omega) (v s)).trans (hvbound s hs)).trans (le_max_left _ _)
    calc
      _ ≤ K * ‖realize (m + 2) (u s - v s)‖ := rhs_sub_norm_le m hν _ _ hbU hbV
      _ ≤ K * ((U + V) * s) := mul_le_mul_of_nonneg_left (hdiff s hs) hK
      _ = _ := by ring
  have hforcing : ∀ s ∈ Icc (0 : ℝ) Δ,
      ‖projected m (f s) - projected m (f 0)‖ ≤ L * s := by
    intro s hs
    unfold projected
    rw [← map_sub]
    exact (projection_norm_le _ _).trans (hflip s hs)
  let e : ℝ → Sobolev (m : ℝ) := fun s =>
    realize m (u s) + s • projected m (f 0) - realize m (v s)
  let ed : ℝ → Sobolev (m : ℝ) := fun s =>
    SmoothFreeEvolution.rhs m ν (u s) + projected m (f 0) -
      PhysicalControlReachability.rhs m ν (v s) (f s)
  have he : ∀ s ∈ Icc (0 : ℝ) Δ, HasDerivAt e (ed s) s := by
    intro s hs
    simpa only [e, ed, u, id_eq, one_smul] using ((D.hasDerivAt (v 0) hv₀ m s hs.1).fun_add
      ((hasDerivAt_id s).smul_const (projected m (f 0)))).fun_sub (hvm s hs)
  have hed : ∀ s ∈ Icc (0 : ℝ) Δ,
      ‖ed s‖ ≤ defectConstant m ν M F L * Δ := by
    intro s hs
    have heq : ed s =
        (SmoothFreeEvolution.rhs m ν (u s) - SmoothFreeEvolution.rhs m ν (v s)) -
          (projected m (f s) - projected m (f 0)) := by
      dsimp [ed]
      rw [forced_rhs_eq]
      change _ + _ - (_ + projected m (f s)) = _
      abel
    rw [heq]
    calc
      _ ≤ ‖SmoothFreeEvolution.rhs m ν (u s) - SmoothFreeEvolution.rhs m ν (v s)‖ +
          ‖projected m (f s) - projected m (f 0)‖ := norm_sub_le _ _
      _ ≤ K * (U + V) * s + L * s := add_le_add (hdrift s hs) (hforcing s hs)
      _ = defectConstant m ν M F L * s := by
        dsimp [defectConstant, K, U, V, B]
        ring
      _ ≤ defectConstant m ν M F L * Δ :=
        mul_le_mul_of_nonneg_left hs.2 (defectConstant_nonneg m hν hM hF hL)
  have he₀ : e 0 = 0 := by simp only [e, hu₀, zero_smul, add_zero, sub_self]
  have h := norm_displacement_le he hed Δ ⟨hΔ.le, le_rfl⟩
  calc
    _ = ‖e Δ‖ := rfl
    _ ≤ (defectConstant m ν M F L * Δ) * Δ := by simpa only [he₀, sub_zero] using h
    _ = _ := by ring

/-- The same actual local defect on any physical reference time window.
The constants do not depend on the window's initial time. -/
theorem window_defect_le {ν : ℝ} (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (hν : 0 ≤ ν) {M F L a Δ : ℝ} (hM : 0 ≤ M) (hF : 0 ≤ F) (hL : 0 ≤ L)
    (hΔ : 0 < Δ) (hsmall : Δ ≤ stepThreshold m M)
    (v f : ℝ → SmoothField)
    (hva : ∀ p, divergence (v a : Plane → Plane) p = 0)
    (hvm : ∀ s ∈ Icc a (a + Δ),
      HasDerivAt (fun r => realize m (v r))
        (PhysicalControlReachability.rhs m ν (v s) (f s)) s)
    (hvhigh : ∀ s ∈ Icc a (a + Δ),
      HasDerivAt (fun r => realize (m + 2) (v r))
        (PhysicalControlReachability.rhs (m + 2) ν (v s) (f s)) s)
    (hvbound : ∀ s ∈ Icc a (a + Δ), ‖realize (m + 4) (v s)‖ ≤ M)
    (hfbound : ∀ s ∈ Icc a (a + Δ), ‖realize (m + 2) (f s)‖ ≤ F)
    (hflip : ∀ s ∈ Icc a (a + Δ),
      ‖realize m (f s) - realize m (f a)‖ ≤ L * (s - a)) :
    ‖realize m (D.curve (v a) Δ) + Δ • projected m (f a) - realize m (v (a + Δ))‖ ≤
      defectConstant m ν M F L * Δ ^ 2 := by
  have hshift : ∀ s ∈ Icc (0 : ℝ) Δ, a + s ∈ Icc a (a + Δ) := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have h := local_defect_le D m hν hM hF hL hΔ hsmall
    (fun s => v (a + s)) (fun s => f (a + s))
    (by simpa only [add_zero] using hva) ?_ ?_
    (fun s hs => hvbound (a + s) (hshift s hs))
    (fun s hs => hfbound (a + s) (hshift s hs)) ?_
  · simpa only [add_zero] using h
  · intro s hs
    simpa only [Function.comp_def, one_smul] using
      (hvm (a + s) (hshift s hs)).scomp s ((hasDerivAt_id s).const_add a)
  · intro s hs
    simpa only [Function.comp_def, one_smul] using
      (hvhigh (a + s) (hshift s hs)).scomp s ((hasDerivAt_id s).const_add a)
  · intro s hs
    simpa only [add_zero, add_sub_cancel_left] using hflip (a + s) (hshift s hs)

end FlowAnalysis.PhysicalSplittingDefect
