module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.ContinuousControls.Reach
public import ControlFoundations.PairedFree
public import ControlFoundations.ForceCost
public import ControlFoundations.ForcedFlowPhysical

/-!
# Free comparison with continuous parameter dependence of controls

Adapted from ControlFoundations.ForcedFreeComparison (Apache-2.0). A finite family
of controls is allowed here, and the zero signals are chosen simultaneously
for the whole parameter family.
-/

@[expose] public noncomputable section
namespace Planar.ContinuousControls

open FlowAnalysis Set ControlFoundations Registry ForcedEvolution PhysicalControlWords
open ForcedReach (FreeEndpoint)
open PhysicalObservations (realization)
open ForcedStability (rate forceCost)
open ForceCost (Q)

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

variable {ι : Type} [Fintype ι] {ν T : ℝ} {m : ℕ} {f : ℝ → L2}
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {G : ι → C(Torus,Registry.Plane)}

/-- Cutting a free arc at an earlier time gives one continuous family of
endpoints. Every coefficient and all of its time derivatives are zero at
every parameter. -/
theorem shortens (he : FreeEndpoint m ν T f) {a Δ : ℝ} (hΔ : 0 < Δ)
    (E : C(phase m, C(Icc (0:ℝ) Δ,phase m))) (x : C(K,phase m))
    (hs : ∀ p : K, ∀ t : ℝ, ∀ ht : 0 < t, ∀ ht' : t ≤ Δ,
      ∃ u, Solution ν t (realization m (x p).val) (fun r => f (a+r)) u ∧
        u t = realization m (E (x p) ⟨t,ht.le,ht'⟩).val) :
    PairedMesh.Shortens (evolution K G m ν T f he) a (a+Δ) x
      ⟨fun p => E (x p) ⟨Δ,hΔ.le,le_rfl⟩,
        (E.continuous.comp x.continuous).eval continuous_const⟩ := by
  let τ : ℝ → Icc (0:ℝ) Δ := fun s => ⟨clamp Δ (s-a), clamp_mem hΔ.le _⟩
  have hτ : Continuous τ :=
    ((clamp_continuous Δ).comp (continuous_id.sub continuous_const)).subtype_mk _
  let y : ℝ → C(K,phase m) := fun t =>
    ⟨fun p => E (x p) (τ t), (E.continuous.comp x.continuous).eval continuous_const⟩
  have hc : Continuous y := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (E.continuous.comp (x.continuous.comp continuous_snd)).eval (hτ.comp continuous_fst)
  have hr (t : ℝ) (ht : t ∈ Ioo a (a+Δ)) :
      (evolution K G m ν T f he).reaches a t x (y t) := by
    apply reaches_free he ht.1.le
    intro p
    have hs₁ := sub_pos.mpr ht.1
    have hs₂ : t - a ≤ Δ := by linarith [ht.2]
    have hτ' : τ t = ⟨t-a,hs₁.le,hs₂⟩ :=
      Subtype.ext (clamp_eq (show t-a ∈ Icc 0 Δ from ⟨hs₁.le, hs₂⟩))
    obtain ⟨u,hu,hend⟩ := hs p (t-a) hs₁ hs₂
    refine ⟨u,hu,?_⟩
    change u (t-a) = realization m (E (x p) (τ t)).val
    rw [hτ']
    exact hend
  have ht : τ (a+Δ) = ⟨Δ,hΔ.le,le_rfl⟩ := by
    apply Subtype.ext
    change clamp Δ (a+Δ-a) = Δ
    rw [add_sub_cancel_left,clamp_eq (right_mem_Icc.mpr hΔ.le)]
  have h := PairedMesh.shorten_of_continuous (lt_add_of_pos_right a hΔ)
    y hc.continuousWithinAt hr
  unfold y at h
  rw [ht] at h
  exact h

open CanonicalLinearizedProjection (Family)

/-- The physical comparison estimate on free arcs for the evolution
requiring joint continuity of every time derivative of the controls. -/
theorem comparison_of_approximation (m : ℕ) (hm : 1 ≤ m) (hν : 0 < ν)
    {F : ℕ → Family} (hf : ForceCost.Approx m T f F)
    (K : Type*) [TopologicalSpace K] [CompactSpace K]
    (G : ι → C(Torus,Registry.Plane)) (he : FreeEndpoint m ν T f)
    (D : SmoothFreeEvolution.Data (ν / period^2)) (M : ℝ) (hM : 0 ≤ M) :
    PairedReference.FreeComparison (evolution K G m ν T f he) (fun U p => (U p).val)
      D (Q m f (forceCost m (ν/period^2))) M (rate m (ν/period^2) (M+1)) := by
  have hν' := div_pos hν (sq_pos_of_pos period_pos)
  intro a Δ ha hΔ hb x
  change a + Δ ≤ T at hb
  have hF := hf.shifted ha hΔ.le hb
  obtain ⟨E,hE⟩ := exists_flow m hm hν' hΔ (fun n => ForceCost.shift a (F n)) hF.cauchy
  refine ⟨_,shortens he hΔ E x (fun p =>
    flow_solution m hν hΔ hF.memLp _ hF.energy (x p) (E (x p)) (hE (x p))),?_⟩
  intro p w hw hhigh hsmall
  exact ForcedComparison.flow_free m hm hν' hΔ (add_nonneg hM zero_le_one)
    D (fun n => ForceCost.shift a (F n)) (x p) (E (x p)) (hE (x p))
    (hf.shift_cost (forceCost m (ν/period^2)) ha hΔ.le hb) w hw hhigh hsmall

end Planar.ContinuousControls
