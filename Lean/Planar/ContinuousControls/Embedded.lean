module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.ContinuousControls.Criterion
public import ControlFoundations.TerminalSmoothing

/-! # Theorem 2.3 for any embedded profile disk

Only the disk of radius 3a must embed in the torus. In the saturation
argument the smaller disk for testing can be reduced independently of a.
The physical formula below uses the distance and velocity scales for
period 2π throughout the original disk.
-/

@[expose] public noncomputable section
namespace Planar.ContinuousControls
open Set FlowAnalysis ControlFoundations Planar.FourierControl
open LocalizedBoundary.Spatial (Plane)
open RealSmoothSobolev (SmoothField realize)
open ControlFoundations.PhysicalObservations (strong lift_representativeField toL2_representativeField
  realization_realize)
open ControlFoundations.Registry (period period_pos)
open Planar.Interior Planar.Dependency Planar.TorusCriterion
open LocalTorusForcing (toTorus)
local notation "𝔻" => Planar.Interior.Shifts.disk
local notation "χ" => Complex.equivRealProdCLM
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1700000

variable {a : ℝ} {z x : Plane}

/-- The shrinking lens argument in an injective chart, for any space containing the periodized cell. -/
theorem saturation_of_embedded_cell (ha : 0 < a) (ho : Flat (𝔻 z (3*a)))
    (hu : TwoDisk.Supported (𝔻 z (3*a)) (moveChart z (cell a)))
    {H : Submodule ℝ SmoothField} (hH : H ≤ (strong 1).comap (realize 1))
    (hw : wrap hu ∈ H) : LocallySaturating H := by
  have h := cell_setup ha
  obtain ⟨hle,hc,hr⟩ := generated_admissible H
  have hrot := chart_rotates ho hc hr
  have hint := mixed_of_returns hc hr (generated_mean hH)
  have hmem := (ho.rep hu).mem.mpr (show realize 1 (wrap hu) ∈ generated H from hle hw)
  obtain ⟨y,hD,hd,ht⟩ := translated_differences h (z := z) Subset.rfl hrot hmem
  rw [Dependency.translated_seed] at hd ht
  have hsr : a/1000 < a/320 := by linarith
  have hρ : a/320 < a/20/8 := by linarith
  have hp : 𝔻 (z+χ (Centres.p a)) (a/320) ⊆ 𝔻 z (3*a) := move_disk
    ((TwoDisk.subdisk_same (by positivity : 0 < a/320) (show a/320 ≤ a/8 by linarith)).trans
      ((h.geo.inner h.geo.orbit).trans h.inside)) Subset.rfl
  let d := min (a/20/8-a/320) (1/4)
  have hd' : 0 < d := lt_min (sub_pos.mpr hρ) (by norm_num)
  have hsub := TwoDisk.subdisk_same (c := y) hd' (min_le_left _ _)
  refine ⟨y,d,hd',by linarith [show d ≤ 1/4 from min_le_right _ _],?_⟩
  intro U hU hUS
  have hV : supportedIn U (toTorus '' 𝔻 y (a/20/8-a/320)) := hUS.trans (image_mono hsub)
  have he := Overlap.torus_geometric ho hc hint (by positivity : 0 < a/1000) hsr hρ hp hD hd ht
    hU hU hV hV
  rw [B,map_smul]
  exact (generated H).smul_mem _ he

private theorem cell_supported (z : Plane) (ha : 0 < a) :
    TwoDisk.Supported (𝔻 z (3*a)) (moveChart z (cell a)) := by
  simpa only [add_zero,cell] using move_inside (cell_setup ha).whole z

private theorem repeated_eq (z : Plane) (ha : 0 < a) :
    ScalarForcing.repeated z ha 0 = wrap (cell_supported z ha) := Subtype.ext (repeated_cell z ha)

theorem embedded_rep (ha : 0 < a) (ho : Flat (𝔻 z (3*a))) :
    Represents (𝔻 z (3*a)) (moveChart z (cell a)) (ScalarForcing.repeated z ha 0) := by
  rw [repeated_eq]
  exact ho.rep _

theorem embedded_saturation (ha : 0 < a) (ho : Flat (𝔻 z (3*a))) :
    LocallySaturating (spanFamily (fun _ : Unit => ScalarForcing.repeated z ha 0)) := by
  rw [repeated_eq]
  have hu := cell_supported z ha
  have hH := phase_span (g := fun _ : Unit => wrap hu)
    (fun _ => wrap_sol hu) (fun _ => wrap_mean hu)
  exact saturation_of_embedded_cell ha ho hu hH (Submodule.subset_span ⟨(),rfl⟩)

theorem all_orders_embedded (ha : 0 < a) (ho : Flat (𝔻 z (3*a))) :
    Periodic.AllOrders (ScalarForcing.field z ha) := by
  have hs := embedded_saturation ha ho
  rw [ScalarForcing.field,repeated_eq]
  rw [repeated_eq] at hs
  exact scalar_control (periodic_control_via_3_3 _
    (fun _ => wrap_sol _) (fun _ => wrap_mean _) hs)

private theorem disk_scale :
    period • x ∈ 𝔻 (period • z) (3*(period*a)) ↔ x ∈ 𝔻 z (3*a) := by
  change Profile.sq (period • x - period • z) < _ ↔ Profile.sq (x-z) < _
  rw [← smul_sub]
  have h : Profile.sq (period • (x-z)) = period^2 * Profile.sq (x-z) := by
    simp only [Profile.sq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [h,show (3*(period*a))^2 = period^2 * (3*a)^2 by ring,
    mul_lt_mul_iff_right₀ (sq_pos_of_pos period_pos)]

theorem embedded_formula (ha : 0 < a) (ho : Flat (𝔻 z (3*a))) :
    EqOn (Registry.lift (ScalarForcing.field z ha)) (Profile.raw (period*a) (period • z))
      (𝔻 (period • z) (3*(period*a))) := by
  intro y hy
  obtain ⟨x,rfl⟩ : ∃ x : Plane, period • x = y := ⟨_,smul_inv_smul₀ period_pos.ne' y⟩
  rw [ScalarForcing.field,lift_representativeField,PeriodGeometry.rescale_apply,
    inv_smul_smul₀ period_pos.ne',(embedded_rep ha ho).eq (disk_scale.mp hy)]
  exact cell_physical ha z x

theorem embedded_nonzero (ha : 0 < a) (ho : Flat (𝔻 z (3*a))) :
    Registry.toL2 (ScalarForcing.field z ha) ≠ 0 := by
  intro hz
  rw [ScalarForcing.field,toL2_representativeField,← realization_realize 0] at hz
  have h0 : ScalarForcing.repeated z ha 0 = 0 := by
    apply RealSmoothSobolev.realize_injective 0
    apply TerminalSmoothing.realization_injective 0
    rw [map_zero,map_zero,hz]
  let y := period • z + Profile.c (period*a)
  have hp := mul_pos period_pos ha
  have hy : y ∈ 𝔻 (period • z) (3*(period*a)) := by
    change Profile.sq (period • z + Profile.c (period*a) - period • z) < (3*(period*a))^2
    rw [add_sub_cancel_left,Profile.c_radius]
    nlinarith [sq_pos_of_pos hp]
  have h := (embedded_formula ha ho) hy
  rw [ScalarForcing.field,lift_representativeField,PeriodGeometry.rescale_apply,h0] at h
  change period • (0 : Plane) = _ at h
  rw [smul_zero] at h
  apply Profile.nonzero hp (period • z)
  rw [Profile.W,Function.comp_apply,← h,map_zero]

/-- The exact physical disk, without any requirement on a circumscribed square. -/
structure EmbeddedProfile (z : Plane) (a : ℝ) (W : C(Registry.Torus, Plane)) : Prop where
  open_image : IsOpen (Registry.toTorus '' 𝔻 z (3*a))
  formula : EqOn (Registry.lift W) (Profile.raw a z) (𝔻 z (3*a))
  smooth : Registry.IsSmooth W
  support : tsupport W ⊆ Registry.toTorus '' 𝔻 z (3*a)
  compact : HasCompactSupport W
  solenoidal : ∀ x, Registry.divergence (Registry.lift W) x = 0
  mean_zero : (∫ q, W q ∂Registry.haar) = 0
  nonzero : Registry.toL2 W ≠ 0

theorem embedded_image (z : Plane) (a : ℝ) :
    (PeriodGeometry.torusScale period_pos) '' (toTorus '' 𝔻 z (3*a)) =
      Registry.toTorus '' 𝔻 (period • z) (3*(period*a)) := by
  ext q
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,disk_scale.mpr hx,(PeriodGeometry.torusScale_toTorus period_pos x).symm⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,rfl⟩ : ∃ x : Plane, period • x = y := ⟨_,smul_inv_smul₀ period_pos.ne' y⟩
    exact ⟨_,⟨x,disk_scale.mp hy,rfl⟩,PeriodGeometry.torusScale_toTorus period_pos x⟩

/-- Theorem 2.3 at the given chart centre and radius, including all orders
of the physical terminal estimate and arbitrary finite observations. -/
theorem theorem_2_3_embedded (ha : 0 < a) (ho : Flat (𝔻 z (3*a))) :
    EmbeddedProfile (period • z) (period*a) (ScalarForcing.field z ha) ∧
      Periodic.AllOrders (ScalarForcing.field z ha) := by
  let D := Registry.toTorus '' 𝔻 (period • z) (3*(period*a))
  have hopen : IsOpen D := by
    rw [show D = _ from (embedded_image z a).symm]
    exact (PeriodGeometry.torusScale period_pos).isOpenMap _
      (PeriodicFlowTorus.toTorus_isOpenQuotientMap.isOpenMap _ ho.isOpen)
  have hs : tsupport (onTorus (ScalarForcing.repeated z ha 0)) ⊆
      (PeriodGeometry.torusScale period_pos) ⁻¹' D := by
    rw [show D = _ from (embedded_image z a).symm]
    exact fun q hq => mem_image_of_mem _ ((embedded_rep ha ho).supp hq)
  have hz : PhysicalMean.physicalMean (ScalarForcing.repeated z ha 0) = 0 := by
    rw [repeated_eq]
    exact wrap_mean _
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := PulseFamilies.profiles_of_pair (ω := D)
    (fun _ : Fin 2 => ScalarForcing.repeated z ha 0) (fun _ => hs)
    (fun _ => ScalarForcing.repeated_solenoidal z ha 0) (fun _ => hz)
  exact ⟨⟨hopen,embedded_formula ha ho,h₁ 0,h₂ 0,h₃ 0,h₄ 0,h₅ 0,embedded_nonzero ha ho⟩,
    all_orders_embedded ha ho⟩

/-- The same theorem with both geometric parameters specified directly in
physical units and injectivity tested on the physical torus. -/
theorem theorem_2_3_physical (ha : 0 < a) (hi : InjOn Registry.toTorus (𝔻 z (3*a))) :
    EmbeddedProfile z a (ScalarForcing.field (period⁻¹ • z) (div_pos ha period_pos)) ∧
      Periodic.AllOrders (ScalarForcing.field (period⁻¹ • z) (div_pos ha period_pos)) := by
  have he : period • period⁻¹ • z = z := smul_inv_smul₀ period_pos.ne' _
  have hm : period*(a/period) = a := mul_div_cancel₀ a period_pos.ne'
  have ho : Flat (𝔻 (period⁻¹ • z) (3*(a/period))) := by
    refine ⟨Shifts.disk_open _ _,?_⟩
    intro x hx y hy h
    have hx' := disk_scale.mpr hx
    have hy' := disk_scale.mpr hy
    rw [he,hm] at hx' hy'
    have h' := congrArg (PeriodGeometry.torusScale period_pos) h
    rw [PeriodGeometry.torusScale_toTorus,PeriodGeometry.torusScale_toTorus] at h'
    exact smul_right_injective _ period_pos.ne' (hi hx' hy' h')
  have h := theorem_2_3_embedded (div_pos ha period_pos) ho
  rw [he,hm] at h
  exact h

/-- The field constructed by the formula in the physical disk and set to zero
off its image is unique. Hence Theorem 2.3 applies directly to that field. -/
theorem theorem_2_3_of_formula (ha : 0 < a) (hi : InjOn Registry.toTorus (𝔻 z (3*a)))
    (W : C(Registry.Torus, Plane))
    (hw : EqOn (Registry.lift W) (Profile.raw a z) (𝔻 z (3*a)))
    (hz : ∀ q ∉ Registry.toTorus '' 𝔻 z (3*a), W q = 0) :
    EmbeddedProfile z a W ∧ Periodic.AllOrders W := by
  obtain ⟨hP,hA⟩ := theorem_2_3_physical ha hi
  have he : W = ScalarForcing.field (period⁻¹ • z) (div_pos ha period_pos) := by
    ext1 q
    by_cases hq : q ∈ Registry.toTorus '' 𝔻 z (3*a)
    · obtain ⟨x,hx,rfl⟩ := hq
      exact (hw hx).trans (hP.formula hx).symm
    · exact (hz q hq).trans (image_eq_zero_of_notMem_tsupport (mt (@hP.support q) hq)).symm
  rw [he]
  exact ⟨hP,hA⟩

end Planar.ContinuousControls
