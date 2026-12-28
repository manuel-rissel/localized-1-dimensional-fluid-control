module
public import SingleControl.ConeTraceEquation

/-! # Compact families of controls and effective nonlinear endpoints -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 1000000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

open Planar.ArcControl SingleControl.Pulse
variable {c : Arcs Ω Γ} {h : Domain Ω Γ} {f : Lp (H Ω) 2 (time T)} {g : Signals c T}
variable {P : Type} [TopologicalSpace P] {m : ℕ} {ε : ℝ}

/-- For an interval starting at zero the pulse shape already gives
interior support, even at the first and last time slots. -/
theorem whole_signals (A : Program P m) (hT : 0 < T)
    {a : P → ℝ → ℝ} (ha : ∀ p, Control T T (a p)) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ hh : 0 < T/(n:ℝ),
      let b := fun p => a p + A.signals n 0 (T/n) hh p
      (∀ p, Control T T (b p)) ∧
      (∀ p, primitive (b p) T = primitive (a p) T) ∧
      ∀ p t, |primitive (b p) t - primitive (a p) t| < ε := by
  have ht : Tendsto (fun n : ℕ => T/n * A.base.coefficient) atTop (𝓝 0) := by
    simpa using (tendsto_natCast_atTop_atTop.const_div_atTop T).mul_const A.base.coefficient
  filter_upwards [eventually_gt_atTop 0, A.base.eventually_fine T,
    ht.eventually (gt_mem_nhds hε)] with n hn hf hb
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hh := div_pos hT hp
  have he : 0 + n * (T/n) = T := by rw [mul_div_cancel₀ _ hp.ne',zero_add]
  let S (p : P) := (A.data p).slots (n := n) 0 (T/n) hh
  have hs (p) : Packed T T (S p) :=
    (A.data p).packed hh hf le_rfl (sub_nonpos.mpr le_rfl) he.le
  exact ⟨hh,fun p => ((hs p).background (ha p)).1,fun p => ((hs p).background (ha p)).2,
    fun p t => ((hs p).perturbation (ha p) (mul_nonneg hh.le A.base.coeff_nonneg)
      ((A.data p).slot_bound 0 hh hf.1) t).trans_lt hb⟩

theorem time_inner (T : ℝ) : ∀ᵐ r ∂time T, r ∈ Ioo (0:ℝ) (0+T) := by
  rw [zero_add,time,← restrict_Ioo_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ioo

/-- The effective wall equation includes the arbitrary base signal
and the time-dependent correction. This estimate is uniform over all
drifts with the specified bound. -/
theorem effective_error [CompactSpace P] (h : Domain Ω Γ) (hT : 0 < T)
    (hν : 0 < ν) (l : VelocityInterpolation Ω K) (x : H Ω) (M : ℝ)
    (f : Lp (H Ω) 2 (time T)) {D G : P → Signals c T}
    (hc : Continuous D) (hg : Continuous G) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p (d : Signals c T), ‖D p-d‖ < δ →
      ∀ B : V Ω T →L[ℝ] Load Ω T, Bounded B M →
      ∀ (w v : V Ω T) (U W : ℝ → H Ω),
        ArcPath h l ν x B f (G p+d) w U →
        ArcPath h l ν x B f (G p+D p) v W → ∀ t ∈ Icc 0 T,
          ‖U t-W t‖ + ‖w-v‖ < ε := by
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn (hg.add hc).continuousOn
  refine (arc_stability h hT.le hν l x M R f c).elim ?_
  intro C hC
  refine ⟨ε/C,div_pos hε hC.1,?_⟩
  intro p d hd B hB w v U W a b t ht
  refine (hC.2 B hB (G p+d) (G p+D p) (hR p (mem_univ _)) w v U W a b t ht).trans_lt ?_
  rw [add_sub_add_left_eq_sub,norm_sub_rev]
  exact (lt_div_iff₀' hC.1).mp hd

/-- Approximate the nonlinear trajectory of the effective equation
using the sampled directions of an actual family of scalar controls.
The comparison is between effective equations. The oscillatory limit
for the physical equations is a separate issue. -/
theorem effective_controls [CompactSpace P] [T2Space P]
    (h : Domain Ω Γ) (hT : 0 < T) (hν : 0 < ν)
    (l : VelocityInterpolation Ω K) (x : H Ω) (M : ℝ)
    (f : Lp (H Ω) 2 (time T)) {D G : P → Signals c T}
    (hc : Continuous D) (hg : Continuous G) {q φ : ℝ → ℝ}
    (hd : ∀ p, ∀ᵐ t ∂time T, D p t ∈ (boundary (Inlet.ds c) q φ).carrier)
    {a : P → ℝ → ℝ} (ha : ∀ p, Control T T (a p)) (hε : 0 < ε) :
    ∃ (m : ℕ) (A : Program P m) (u : Fin m → BoundaryData c) (J : Set ℝ),
      (∀ j, 0 < A.base.A j) ∧
      (∀ j, ⇑(u j) =ᵐ[Inlet.ds c] fun y =>
        A.base.A j * φ y * (A.base.valid j).M (A.base.A j * q y)) ∧
      IsCompact J ∧ J ⊆ Ioo 0 T ∧
      (∀ p j, ContDiff ℝ ∞ (A.g p j)) ∧ (∀ p j, tsupport (A.g p j) ⊆ J) ∧
      (∀ j k, Continuous (fun z : P × ℝ => iteratedDeriv k (A.g z.1 j) z.2)) ∧
      ∀ η > 0, ∀ᶠ n : ℕ in atTop, ∃ hh : 0 < T/(n:ℝ),
        let b := fun p => a p + A.signals n 0 (T/n) hh p
        let d := Sampling.sampled (time T) A u 0 T n
        (∀ p, Control T T (b p)) ∧
        (∀ p, primitive (b p) T = primitive (a p) T) ∧
        (∀ p t, |primitive (b p) t - primitive (a p) t| < η) ∧
        Continuous d ∧ ∀ p, ‖D p-d p‖ < ε ∧
          ∀ B : V Ω T →L[ℝ] Load Ω T, Bounded B M →
          ∀ (w v : V Ω T) (U W : ℝ → H Ω),
            ArcPath h l ν x B f (G p+d p) w U →
            ArcPath h l ν x B f (G p+D p) v W → ∀ t ∈ Icc 0 T,
              ‖U t-W t‖ + ‖w-v‖ < ε := by
  refine (effective_error h hT hν l x M f hc hg hε).elim ?_
  intro δ hδe
  have hδ := hδe.1
  have he := hδe.2
  have hl := half_pos (lt_min hδ hε)
  obtain ⟨m,A,u,J,V,hA,hu,hJ,hj,hs,hb,hg',_,hv,hv'⟩ :=
    program hc hd isOpen_Ioo (time_inner T) hl
  rw [zero_add] at hj
  refine ⟨m,A,u,J,hA,hu,hJ,hj,hs,hb,hg',?_⟩
  intro η hη
  have hcont (j) : Continuous (fun z : P × ℝ => A.g z.1 j z.2) := by
    simpa using hg' j 0
  filter_upwards [whole_signals A hT ha hη,
    Sampling.sampled_uniform A u hcont hv' (time_inner T) hT hl] with n hn hn'
  obtain ⟨hh,hb',hi,hp⟩ := hn
  refine ⟨hh,hb',hi,hp,Sampling.sampled_continuous _ _ _ _ _ _,?_⟩
  intro p
  have he' : ‖D p - Sampling.sampled (time T) A u 0 T n p‖ < min δ ε :=
    (norm_sub_le_norm_sub_add_norm_sub _ (V p) _).trans_lt
      ((add_lt_add (hv p) (hn' p)).trans_eq (add_halves _))
  exact ⟨he'.trans_le (min_le_right _ _),he p _ (he'.trans_le (min_le_left _ _))⟩
end SingleControl.Cone.Rough
