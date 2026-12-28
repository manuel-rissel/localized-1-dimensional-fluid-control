module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.WeakPulseFamilies
public import ControlFoundations.DirectConstants

/-! # Matching observable components of a finite-dimensional correction -/

@[expose] public section
noncomputable section
namespace ControlFoundations.DirectControl

open Set Metric FlowAnalysis Registry PhysicalObservations PulseFamilies

attribute [local irreducible] TorusSobolev.HasOrder

/-- Every test in E orthogonal to both actuators is spatially constant. -/
def Detects (G : Fin 2 → C(Torus,Registry.Plane)) (E : Submodule ℝ L2) : Prop :=
  ∀ e ∈ E, (∀ i, pairing (toL2 (G i)) e = 0) → e ∈ WeakControl.constants

def observed (G : Fin 2 → C(Torus,Registry.Plane)) : Submodule ℝ L2 :=
  Submodule.span ℝ (Set.range fun i => toL2 (G i)) ⊔ WeakControl.constants

instance observed_finite (G : Fin 2 → C(Torus,Registry.Plane)) :
    FiniteDimensional ℝ (observed G) := by
  have hS : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun i => toL2 (G i))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hC : FiniteDimensional ℝ WeakControl.constants :=
    Module.finite_of_finrank_pos (by rw [DirectCorrection.constants_dimension]; decide)
  unfold observed
  infer_instance

theorem detects_observed {ω : Set Torus} {G : Fin 2 → C(Torus,Registry.Plane)}
    (hg : Registry.Profiles ω G) {E : Submodule ℝ L2} (he : E ≤ observed G) :
    Detects G E := DirectCorrection.annihilator_of_le_sup E G hg he

/-- The spatial change of period and the Fourier normalization give the
factor (2π)² in the ordinary-volume norm. -/
theorem terminal {r : ℕ} {ε : ℝ} {E : Submodule ℝ L2}
    (z : PeriodRealSobolev.Space period_pos (r : ℝ)) (y : TorusSobolev.Sobolev (r : ℝ))
    (he : ‖y - PeriodRealSobolev.normalize period_pos (r : ℝ) z‖ < ε / period^2)
    (hp : SameProjection E (realization r y) z.val) :
    Terminal r ε E (realization r y) z.val := by
  let Y := PeriodRealSobolev.rescale period_pos (r : ℝ) y
  refine ⟨SobolevNorm.memHs r Y,SobolevNorm.memHs r (Y-z),?_,hp⟩
  change hsNorm r (Y-z).val < ε
  rw [SobolevNorm.hsNorm_eq]
  have hconv : Y-z = PeriodRealSobolev.rescale period_pos (r : ℝ)
      (y - PeriodRealSobolev.normalize period_pos (r : ℝ) z) := by
    rw [map_sub,PeriodRealSobolev.rescale_normalize]
  rw [hconv]
  have hn := PeriodRealSobolev.volumeNorm_two_pi_rescale (r : ℝ) (Nat.cast_nonneg r)
    (y - PeriodRealSobolev.normalize period_pos (r : ℝ) z)
  exact hn.trans_lt ((lt_div_iff₀' (sq_pos_of_pos period_pos)).mp he)

set_option maxHeartbeats 1200000 in
theorem match_pair {ω : Set Torus} (g : Fin 2 → RealSmoothSobolev.SmoothField)
    (hg : Registry.Profiles ω (fun i => representativeField (g i)))
    (hd : ∀ i, g i ∈ PhysicalPhaseSpace.solenoidalFields)
    (ha : Approximation g)
    {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) (r : ℕ)
    (u₀ target : L2) (hu : Velocity u₀) (ht : Velocity target) (hreg : MemHs r target)
    (hm : mean target = mean u₀) (ε : ℝ) (hε : 0 < ε)
    (E : Submodule ℝ L2) [FiniteDimensional ℝ E]
    (hE : Detects (fun i => representativeField (g i)) E) :
    ∃ c : Fin 2 → ℝ → ℝ, Admissible T c ∧ ∃ u : ℝ → L2,
      Solution ν T u₀ (totalForce 0 (fun i => representativeField (g i)) c) u ∧
      Terminal r ε E (u T) target := by
  obtain ⟨z,rfl⟩ := (SobolevNorm.memHs_iff r target).mp hreg
  let G := fun i => representativeField (g i)
  let x := PeriodRealSobolev.normalize period_pos (r : ℝ) z
  let Q := (P E).comp (realization r)
  let A := increment r g
  let S := endpoints G ν T r u₀
  have hx : realization r x = z.val :=
    congrArg Subtype.val (PeriodRealSobolev.rescale_normalize period_pos (r : ℝ) z)
  have hfamily : ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η →
      ∃ U : C(closedBall (0 : Amplitude) ρ,TorusSobolev.Sobolev (r : ℝ)),
        (∀ p, U p ∈ S) ∧ (∀ p, ‖U p - (x + A p)‖ < η) := by
    intro ρ _ η hη
    exact weak_family ha hd hν hT r u₀ hu z ht hm
      (⟨Subtype.val,continuous_subtype_val⟩ : C(closedBall (0 : Amplitude) ρ,Amplitude)) η hη
  have hrange : ∀ y ∈ S, Q (y-x) ∈ (Q.comp A).range := by
    rintro y ⟨c,_,u,hsol,hy⟩
    have hconst := WeakControl.constant_projection hg c hsol hm hT.le
    rw [hy] at hconst
    have hconst' : SameProjection WeakControl.constants (realization r y) (realization r x) :=
      (congrArg (SameProjection WeakControl.constants (realization r y)) hx).mpr hconst
    have hzero : ∀ e ∈ E, (∀ i, pairing (toL2 (G i)) e = 0) →
        pairing (realization r y - realization r x) e = 0 := by
      intro e he horth
      rw [← Momentum.observation_apply, map_sub, Momentum.observation_apply,
        Momentum.observation_apply, hconst' e (hE e he horth),sub_self]
    obtain ⟨p,hp⟩ := DirectCorrection.mem_range_of_annihilator E G _ hzero
    refine ⟨p,?_⟩
    change P E (realization r (increment r g p)) = P E (realization r (y-x))
    rw [realization_increment,map_sub]
    exact hp
  obtain ⟨y,⟨c,hc,u,hsol,hy⟩,he,hp⟩ :=
    DirectCorrection.approximate_and_match Q A x S hfamily hrange (ε / period^2)
      (div_pos hε (sq_pos_of_pos period_pos))
  refine ⟨c,hc,u,hsol,?_⟩
  rw [hy]
  apply terminal z y he
  exact (sameProjection_iff E _ _).mpr (hp.trans (congrArg (P E) hx))

end ControlFoundations.DirectControl
