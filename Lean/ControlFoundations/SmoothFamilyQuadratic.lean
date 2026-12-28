module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SmoothFamilyWord
public import ControlFoundations.UniformQuadratic

/-!
# Quadratic extension of smooth compact families

For a given positive duration we fix the middle free interval. The two
rapid changes of velocity can then be realized with the required
accuracy even when their amplitudes are large. The remaining time is
filled at the target. For two steady fields u and v, the single smooth
choice ζ(p) = u - a(p) v produces both signs of the mixed interaction.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SmoothFamily

open Set Metric FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalQuadratic CoreTransportSobolev
open PhysicalObservations (strong)
open FamilyPhysical (direction)
open Families

attribute [local irreducible] TorusSobolev.HasOrder

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {ν T : ℝ} {m : ℕ} {g : Fin 2 → SmoothField}

set_option maxHeartbeats 1000000 in
/-- The negative quadratic diagonal is reached as a uniform endpoint
limit whenever the family admits both signed translations. -/
theorem quadratic (hν : 0 < ν) (hm : 4 ≤ m)
    (ζ : K → SmoothField) (hζ : ∀ p, ζ p ∈ solenoidalFields)
    (hcζ : ∀ n, Continuous (fun p => realize n (ζ p)))
    (Z : C(K,smoothStates m)) (hZ : ∀ p, (Z p).val = realize m (ζ p))
    (hshift : ∀ (U : C(K,smoothStates m)) (r : ℝ),
      (evolution K hν m g T).Relates U (U + r • Z))
    (U W : C(K,smoothStates m)) (hW : ∀ p, (W p).val =
      (U p).val - selfConvection m (ζ p) (smooth _) (periodic _)) :
    (evolution K hν m g T).Relates U W := by
  have hid : (evolution K hν m g T).Relates W W := by
    simpa only [zero_smul,add_zero] using hshift W 0
  apply relates_of_word _ hid
  intro ε hε
  choose v hv hvU using fun p => (mem_smoothStates_iff m _).mp (U p).property
  have hvc : Continuous (fun p => realize m (v p)) :=
    (continuous_subtype_val.comp U.continuous).congr (fun p => (hvU p).symm)
  obtain ⟨ρ,hρ,hclose⟩ := UniformQuadratic.uniform_endpoint m hm hν v ζ hv hζ hvc hcζ hε
  refine ⟨ρ,hρ,?_⟩
  intro δ hδ hδ' U' hU'
  let c := (Real.sqrt δ)⁻¹
  let X := U' + c • Z
  obtain ⟨F,hF,hr,he⟩ := free_family K hν hδ.le m g
  refine ⟨X,F X + (-c) • Z,F,hF.continuousAt,?_,hshift U' c,hshift (F X) (-c),
    (ContinuousMap.dist_lt_iff hε).mpr ?_⟩
  · intro t V p
    rw [add_sub_cancel_left]
    exact hr V p
  · intro p
    obtain ⟨u,hu,hu'⟩ := (mem_smoothStates_iff m _).mp (U' p).property
    have hdist : ‖realize m u - realize m (v p)‖ < ρ := by
      rw [hu',hvU,← dist_eq_norm]
      exact (ContinuousMap.dist_lt_iff hρ).mp hU' p
    have hx : (X p).val = realize m (u + c • ζ p) := by
      change (U' p).val + c • (Z p).val = _
      rw [map_add,map_smul,hu',hZ]
    have hs : u + c • ζ p ∈ solenoidalFields :=
      solenoidalFields.add_mem hu (solenoidalFields.smul_mem c (hζ p))
    change dist ((F X p).val + (-c) • (Z p).val) (W p).val < ε
    rw [dist_eq_norm,he X p _ hs hx,hZ,hW,← hvU,neg_smul,← sub_eq_add_neg]
    exact hclose δ hδ hδ' p u hu hdist

set_option maxHeartbeats 900000 in
/-- Signed mixed interactions of stationary available directions remain
available for compact families. An arbitrary scalar function a is
encoded by the two coefficients 1 and -a before the free interval. -/
theorem available_mixed (hν : 0 < ν) (hm : 4 ≤ m) (u v : SmoothField)
    (hu : u ∈ solenoidalFields) (hv : v ∈ solenoidalFields)
    (hsu : selfConvection m u (smooth _) (periodic _) = 0)
    (hsv : selfConvection m v (smooth _) (periodic _) = 0)
    {d f w : strong m} (hd : d.val = realize m u) (hf : f.val = realize m v)
    (hw : w.val = projectedMixed m u v (smooth _) (smooth _) (periodic _) (periodic _))
    (ha : Available (evolution K hν m g T) d)
    (hb : Available (evolution K hν m g T) f) :
    Available (evolution K hν m g T) w := by
  intro U a
  let ζ := fun p : K => (1 : ℝ) • u + (-a p) • v
  have hζ : ∀ p, ζ p ∈ solenoidalFields := fun p =>
    solenoidalFields.add_mem (solenoidalFields.smul_mem (1 : ℝ) hu)
      (solenoidalFields.smul_mem (-a p) hv)
  have hcζ : ∀ n, Continuous (fun p => realize n (ζ p)) := by
    intro n
    simp only [ζ,map_add,map_smul]
    exact continuous_const.add (a.continuous.neg.smul continuous_const)
  let Z : C(K,smoothStates m) := ContinuousMap.const K (direction m d) +
    (-a) • ContinuousMap.const K (direction m f)
  have hZ : ∀ p, (Z p).val = realize m (ζ p) := by
    intro p
    change d.val + (-a p) • f.val = _
    rw [hd,hf]
    simp only [ζ,map_add,map_smul,one_smul]
  apply quadratic hν hm ζ hζ hcζ Z hZ _ U
  · intro p
    have hq : selfConvection m (ζ p) (smooth _) (periodic _) = (-a p) • w.val := by
      have h := selfConvection_smul_add m u v (smooth _) (smooth _) (periodic _) (periodic _)
        1 (-a p)
      rw [hsu,hsv,← hw,smul_zero,smul_zero,zero_add,add_zero,one_mul] at h
      exact h
    change (U p).val + a p • w.val = _
    rw [hq,neg_smul,sub_neg_eq_add]
  · intro Y r
    have h := (evolution K hν m g T).trans (ha Y (ContinuousMap.const K r))
      (hb _ (ContinuousMap.const K r * (-a)))
    have he : Y + ContinuousMap.const K r • ContinuousMap.const K (direction m d) +
        (ContinuousMap.const K r * (-a)) • ContinuousMap.const K (direction m f) =
        Y + r • Z := by
      ext1 p
      change Y p + r • direction m d + (r * -a p) • direction m f =
        Y p + r • (direction m d + (-a p) • direction m f)
      rw [smul_add,smul_smul,add_assoc]
    rwa [he] at h

end ControlFoundations.SmoothFamily
