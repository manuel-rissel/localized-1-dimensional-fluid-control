module
public import SingleControl.ConeMeasurable

/-! # Time-dependent spatial velocities with a uniform essential bound -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 480000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}



variable {Z : ℝ → H Ω} {L : ℝ → Scalar Ω →L[ℝ] H Ω}

/-- A measurable field of spatial velocities bounded uniformly almost
everywhere in space-time. The time representative lies in spatial L². -/
structure Velocity (T M : ℝ) (Z : ℝ → H Ω) : Prop where
  measurable : AEStronglyMeasurable Z (time T)
  bound : ∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict Ω, ‖Z t x‖ ≤ M

def Multiplies (T : ℝ) (Z : ℝ → H Ω) (L : ℝ → Scalar Ω →L[ℝ] H Ω) : Prop :=
  ∀ᵐ t ∂time T, ∀ ω : Scalar Ω, ∀ᵐ x ∂volume.restrict Ω, L t ω x = ω x • Z t x

theorem Velocity.spatial (hz : Velocity T M Z) :
    ∃ L, Multiplies T Z L := by
  classical
  have ex (t : ℝ) : ∃ D : Scalar Ω →L[ℝ] H Ω,
      (∀ᵐ x ∂volume.restrict Ω, ‖Z t x‖ ≤ M) →
        ∀ ω : Scalar Ω, ∀ᵐ x ∂volume.restrict Ω, D ω x = ω x • Z t x := by
    by_cases h : ∀ᵐ x ∂volume.restrict Ω, ‖Z t x‖ ≤ M
    · refine (bounded_multiplier (u := Z t) ⟨M,h⟩).elim ?_
      exact fun D hd => ⟨D,fun _ => hd⟩
    exact ⟨0,fun hf => (h hf).elim⟩
  choose L hL using ex
  exact ⟨L,hz.bound.mono fun t ht => hL t ht⟩

theorem Multiplies.bound (hl : Multiplies T Z L) (hz : Velocity T M Z) :
    ∀ᵐ t ∂time T, ∀ ω, ‖L t ω‖ ≤ M * ‖ω‖ := by
  filter_upwards [hl,hz.bound] with t ht hb
  intro ω
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ht ω,hb] with y hy hm
  rw [hy,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)

private theorem test_action (u : TestSpace Ω) :
    ∃ D : H Ω →L[ℝ] H Ω,
      ∀ Y : H Ω, ∀ᵐ y ∂volume.restrict Ω, D Y y = u.val y • Y y := by
  obtain ⟨q,hq,hk,_,he⟩ := (mem_testSpace_iff u.val).mp u.property
  have hm : MemLp q ⊤ (volume.restrict Ω) :=
    hq.continuous.memLp_of_hasCompactSupport hk
  let A : ℝ →L[ℝ] Vec →L[ℝ] Vec := ContinuousLinearMap.lsmul ℝ ℝ
  refine ⟨A.holderL (volume.restrict Ω) ⊤ 2 2 (hm.toLp q),fun Y => ?_⟩
  filter_upwards [A.coeFn_holder (r := 2) (hm.toLp q) Y,hm.coeFn_toLp,he] with y hy h₁ h₂
  exact hy.trans (congrArg (· • Y y) (h₁.trans h₂))

theorem Multiplies.orbit (hl : Multiplies T Z L) (hz : Velocity T M Z)
    (ho : IsOpen Ω) (ω : Scalar Ω) :
    AEStronglyMeasurable (fun t => L t ω) (time T) := by
  obtain ⟨u,hu,hlim⟩ := mem_closure_iff_seq_limit.mp (testSpace_dense ho ω)
  refine aestronglyMeasurable_of_tendsto_ae (f := fun n t => L t (u n)) atTop ?_
    (Eventually.of_forall fun t => ((L t).continuous.tendsto _).comp hlim)
  intro n
  obtain ⟨z,hz'⟩ := hu n
  refine (test_action z).elim ?_
  intro D hD
  refine (D.continuous.comp_aestronglyMeasurable hz.measurable).congr ?_
  filter_upwards [hl] with t ht
  change z.val = u n at hz'
  rw [← hz']
  apply Lp.ext
  filter_upwards [hD (Z t),ht z.val] with x hx hx' using hx.trans hx'.symm
end SingleControl.Cone.Rough
