module
public import SingleControl.Theorems.JointLimitMaterial

/-! # Energy sampling and velocity limits with slot-dependent data -/

@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
open SingleControl.Pulse.Cartesian hiding recover
open scoped InnerProductSpace
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Passive (pairing)
open SingleControl.Calibration (signedDrift)
variable {E Γ : Set Plane} {dom : Domain (interior E) Γ}
  {c : Arcs (interior E) Γ} {p : Densities c} {Y : H (interior E)}
  {Q : Scalar (interior E) →L[ℝ] Scalar (interior E)}
  {n : ℕ} {σ : Fin n → Pulse.Slot} {T Δ γ h C κ R : ℝ}
  {α A₀ : ℝ → ℝ} {g g₀ : Signals c T} {q₀ : Cone.Rough.BoundaryData c} {q₁ : Fin n → Cone.Rough.BoundaryData c}
  {b₁ b₂ : Fin n → ℝ → ℝ}
  {D₁ : Fin n → ℝ → Scalar (interior E)} {L₁ : Fin n → ℝ → H (interior E)}
  {f : Drive (interior E) T} {x : Solenoidal (interior E)}
  {q : Scalar (interior E)} {l : VelocityInterpolation (interior E) R}
  {r : Fin n → Scalar (interior E)} {U : ℝ → H (interior E)}
  {u : ℝ → X (interior E)} {S : Fin n → ℝ}
  {M N : ℝ → Scalar (interior E) →L[ℝ] H (interior E)}
  {P : V (interior E) T →L[ℝ] Load (interior E) T}

open Real
open SingleControl.Pulse.Cartesian.LocalPath (ResidualCost Fits sampleFactor)

variable (m : SlotMaterial dom c Y T Δ γ h C σ α A₀ g g₀ q₁ b₁ b₂ D₁ L₁)
  (op : PassageBounds dom Q σ D₁ h C)

include m in
theorem SlotMaterial.samples {B D : ℝ}
    (hγ : γ ≤ 1) (ha : 0 ≤ B) (hD : ResidualCost dom C C D) (hs : Fits γ B D C h)
    (k : ∀ i, Slice dom (σ i) (γ*h) B (remainder σ D₁ (vorticity (interior E) U))
      (D₁ i) (fun t => A₀ t • Y))
    (hl : ∀ i, Tendsto (remainder σ D₁ (vorticity (interior E) U))
      (𝓝[<] (σ i).stop) (𝓝 (old σ r D₁ i))) :
    ∃ S, Sampled σ D₁ U r S γ h (sampleFactor γ B) := by
  have hg := mul_pos m.schedule.gap m.schedule.step
  choose S hS using fun i => (k i).peak hg.le
  refine ⟨S,fun i => ?_,fun i => (hS i).2.2.2,fun i => ?_⟩
  · obtain ⟨W,hW⟩ := m.path i
    have hsub := slot_in_time m.packed i
    have hv := hD _ _ (σ i).pos ((m.radius i).trans hs.1) _ W hW _
      (m.drift.measurable.mono_set hsub)
      (ae_restrict_of_ae_restrict_of_subset hsub m.drift.bound)
      (S i) (hS i).1 _ (slice_measurable (k i) hg.le) (hS i).2.2.2
    have ht : B*span (σ i) (γ*h) ≤ 1/16 :=
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (pow_le_pow_left₀ (σ i).pos.le (m.radius i) 2)) ha).trans hs.2.2
    have hj := (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (m.radius i))
      (sq_nonneg D)).trans hs.2.1
    have he := m.schedule.gap
    exact (k i).sampled hg ht (hS i).2.1 hv hj (inv_nonneg.mpr he.le)
      (by rw [← mul_assoc,inv_mul_cancel₀ he.ne',one_mul])
      (mul_le_of_le_one_left m.schedule.step.le hγ)
  have he := tendsto_nhds_unique (hl i) (slice_left (k i) hg.le)
  rw [he]
  exact (hS i).2.2.1

include m in
theorem SlotMaterial.velocity_limit (i : Fin n)
    (hb : Before dom Y 0 x f α g Q (ends σ) r U i) :
    Tendsto (Calibration.without dom σ D₁ U) (𝓝[<] (ends σ i))
      (𝓝 (Pulse.Cartesian.recover dom (old σ r D₁ i))) := by
  obtain ⟨_,hQ⟩ := m.path i
  have he := sub_lt_self (σ i).stop (pow_pos (σ i).pos 2)
  have hlim : Tendsto (D₁ i) (𝓝[<] (σ i).stop) (𝓝 (D₁ i (σ i).stop)) := by
    apply (hQ.cont _ (right_mem_Icc.mpr he.le)).tendsto.mono_left
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    exact mem_of_superset (Ioo_mem_nhdsLT he) Ioo_subset_Icc_self
  rw [old,map_sub]
  have ht := (Pulse.Cartesian.recover dom).continuous.continuousAt.tendsto.comp hlim
  refine (hb.velocity_limit.sub ht).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT he] with t ht'
  rw [Calibration.without,active_during m.packed (show t ∈ (σ i).window from ht')]
  rfl

include m op in
theorem SlotMaterial.read_with_left
    (hr : ReadsKicked dom Y x f α g (ends σ) Q q)
    (hY : ProfileLift p Y) (l : VelocityInterpolation (interior E) R)
    (hc : Continuous α) (hT : 0 < T)
    (ht : StrictMono (ends σ)) (hi : ∀ i, ends σ i ∈ Ioo 0 T)
    (hn : Multiplies T (fun t => A₀ t • Y) N) (hp : Transported P N)
    (hs : ∀ r U, (∀ i, Before dom Y 0 x f α g Q (ends σ) r U i) →
      ∃ S, Sampled σ D₁ U r S γ h κ) :
    ∃ d : Calibration.Cut dom T Δ γ h κ C σ l (wallLoad dom 1 f g₀) P,
      Matches d x q Y A₀ Q b₂ D₁ ∧ PriorValues d := by
  obtain ⟨_,_,hy⟩ := hY.velocity dom hc T
  obtain ⟨M,hm⟩ := hy.spatial
  unfold ReadsKicked at hr
  refine (integrate (dom := dom) (p := p) (Y := Y)
    (T := T) (a := 0) (τ := ends σ) (x := x) (f := f) (g := g) (α := α) (q := q) (Q := Q)
    hY l hm hc le_rfl hT ht hi hr).elim fun r hr => ?_
  refine hr.elim fun u hu => ?_
  refine hu.elim fun U hU => ?_
  have hl := hU.1.raw ht hi
  obtain ⟨S,hS⟩ := hs r U hU.2
  refine ⟨m.cut op hl hU.2 hm hn hp hS,⟨hU.1.start,hU.1.finish,rfl,rfl,rfl,rfl,rfl,rfl,hn⟩,
    hS.endpoint,?_⟩
  intro i w
  exact (m.velocity_limit i (hU.2 i)).inner tendsto_const_nhds

end SingleControl.Mesh
