module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControlCriterion
public import ScalarForcing.Recovery

/-! # Local nonlinear terms and pairs of test vortices -/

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
set_option maxHeartbeats 1500000

open LocalTorusForcing (toTorus toTorus_surjective)
open PhysicalMean (quotient quotient_toTorus)
open PhysicalTranslation (translate operator)
open PhysicalTranslatedInteractions (centeredField)
open ForcedGeometry
open Metric

variable {A : Submodule ℝ H1} {a r : ℝ} {z : ℝ × ℝ}

theorem preserves (hr : Returns A)
    (hz : ∀ v : SmoothField, realize 1 v ∈ A → physicalMean v = 0) :
    AdjointStable.Preserves 1 A := by
  intro u W hu hb hau hav hw hd he
  rw [← realize_B] at hb
  exact stationary_return hr u hu (hz _ hau) hb hau zero_lt_one ⟨hw,hd⟩ (hz _ hav) he hav

theorem rules (hc : IsClosed (A : Set H1)) (hr : Returns A)
    (hz : ∀ v : SmoothField, realize 1 v ∈ A → physicalMean v = 0) : Rules (m := 1) A := by
  refine ⟨hc,?_,?_⟩
  · intro u v hu hv h0 _ ha hb
    exact mixed_of_returns hc hr hz u v hu hv (h0.symm ▸ A.zero_mem) ha hb
  · intro u W hu h0 _ ha hb
    exact preserves hr hz u W hu ((h0 1).symm ▸ A.zero_mem) ha hb

def supportedIn (u : SmoothField) (O : Set TorusFourier.Torus) : Prop :=
  tsupport (quotient u (smooth _) (periodic _)) ⊆ O

theorem supportedIn.add {u v : SmoothField} {O : Set TorusFourier.Torus}
    (hu : supportedIn u O) (hv : supportedIn v O) : supportedIn (u+v) O := by
  have h : quotient (u+v : SmoothField) (smooth _) (periodic _) =
      quotient u (smooth _) (periodic _) + quotient v (smooth _) (periodic _) := by
    ext1 q
    obtain ⟨p,rfl⟩ := toTorus_surjective q
    rfl
  unfold supportedIn
  rw [h]
  exact (tsupport_add _ _).trans (union_subset hu hv)

/-- Polarization of Definition 4.1(b). The two input velocities need
no membership condition in the generated space. -/
theorem polar {O : Set TorusFourier.Torus}
    (h : ∀ u : SmoothField, u ∈ solenoidalFields → supportedIn u O → realize 1 (B u) ∈ A)
    (u v : SmoothField) (hu : u ∈ solenoidalFields) (hv : v ∈ solenoidalFields)
    (hsu : supportedIn u O) (hsv : supportedIn v O) :
    LocalInteraction.interaction 1 u v ∈ A := by
  have he : realize 1 (B (u+v)) =
      realize 1 (B u) + LocalInteraction.interaction 1 u v + realize 1 (B v) := by
    simp only [realize_B]
    exact PhysicalQuadratic.selfConvection_add 1 u v (smooth _) (smooth _) (periodic _) (periodic _)
  have hh := h _ (solenoidalFields.add_mem hu hv) (hsu.add hsv)
  rw [he] at hh
  have hm := A.sub_mem (A.sub_mem hh (h _ hv hsv)) (h _ hu hsu)
  rwa [add_sub_cancel_right,add_sub_cancel_left] at hm

theorem nested (z : ℝ × ℝ) (hr : 0 < r) :
    ∃ a : ℝ, 0 < a ∧ a < 1/10 ∧
      (fun q => q - toTorus z) ⁻¹' Profiles.region a ⊆ toTorus '' disk z r := by
  obtain ⟨b,hb,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((disk_open z r).mem_nhds (disk_center z hr))
  let a := min (b/3) (1/20)
  refine ⟨a,by unfold a; positivity,by unfold a; linarith [min_le_right (b/3) ((1:ℝ)/20)],?_⟩
  intro q hq
  obtain ⟨p,hp,he⟩ := hq
  refine ⟨p+z,hsub ?_,?_⟩
  · rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right]
    rw [mem_closedBall,dist_zero_right] at hp
    have : a ≤ b/3 := min_le_left _ _
    linarith
  · change toTorus p = q - toTorus z at he
    have hh : toTorus (p+z) - toTorus z = q - toTorus z := by
      rw [← TorusConvolution.toTorus_sub,add_sub_cancel_right,he]
    exact sub_left_inj.mp hh

theorem translated_seed (ha : 0 < a) (z p : ℝ × ℝ) (hp : ‖RotationPlane.E p‖ < a/100) :
    supportedIn (translate z (centeredField (show 0 < a/1000 by positivity) p))
      ((fun q => q - toTorus z) ⁻¹' Profiles.region a) := by
  apply closure_minimal _ ((Profiles.region_closed a).preimage (continuous_id.sub continuous_const))
  intro q hq
  obtain ⟨x,rfl⟩ := toTorus_surjective q
  change toTorus x - toTorus z ∈ Profiles.region a
  rw [← TorusConvolution.toTorus_sub]
  by_contra hn
  apply hq
  rw [quotient_toTorus,PhysicalTranslation.translate_apply]
  exact Profiles.seed_zero_outside (by positivity) p (by linarith [RotationPlane.norm_E p]) (x-z) hn

theorem pairs (ha : 0 < a) (h : ∀ u : SmoothField, u ∈ solenoidalFields →
    supportedIn u ((fun q => q - toTorus z) ⁻¹' Profiles.region a) → realize 1 (B u) ∈ A) :
    ScalarForcing.LensPairs (m := 1) (pull z A) ha := by
  intro p q hp hq
  change operator 1 z (LocalInteraction.interaction 1 _ _) ∈ A
  rw [LocalInteraction.interaction,operator_mixed]
  exact polar h _ _
    (translated_solenoidal _ (TranslatedInteractions.centeredVortex_divergence zero_lt_one
      (show 0 < a/1000 by positivity) p))
    (translated_solenoidal _ (TranslatedInteractions.centeredVortex_divergence zero_lt_one
      (show 0 < a/1000 by positivity) q))
    (translated_seed ha z p hp) (translated_seed ha z q hq)

/-- The local saturation assumption implies availability of all projected
local zero-mean sources in a possibly smaller, nonempty open region. -/
theorem local_sources (hc : IsClosed (A : Set H1)) (hr : Returns A)
    (hz : ∀ v : SmoothField, realize 1 v ∈ A → physicalMean v = 0)
    (hp : 0 < r) (hl : ∀ u : SmoothField, u ∈ solenoidalFields →
      supportedIn u (toTorus '' disk z r) → realize 1 (B u) ∈ A) :
    ∃ O, IsOpen O ∧ O.Nonempty ∧ SmoothFamily.LocalForcingAvailable 1 A O := by
  obtain ⟨a,ha,hs,hsub⟩ := nested z hp
  have hm : ScalarForcing.LensPairs (m := 1) (pull z A) ha :=
    pairs ha fun u hu h => hl u hu (Subset.trans h hsub)
  have h := ScalarForcing.local_forcing_of_pairs ((rules hc hr hz).pullback z)
    ((mixed_of_returns hc hr hz).pullback z) ha hs hm
  let V := toTorus '' ScalarForcing.Disk.region a
  have ho : IsOpen V :=
    PeriodicFlowTorus.toTorus_isOpenQuotientMap.isOpenMap _ (ScalarForcing.Disk.isOpen_region a)
  have hn : V.Nonempty := ⟨_,_,ScalarForcing.Disk.zero_mem ha,rfl⟩
  obtain ⟨q,hq⟩ := hn
  exact ⟨(fun x => x - toTorus z) ⁻¹' V,ho.preimage (continuous_id.sub continuous_const),
    ⟨q + toTorus z,by simpa only [mem_preimage,add_sub_cancel_right] using hq⟩,
    translated_local z h⟩

/-- Propagation on the torus for the generated space of Definition 4.1.
The adjoint argument follows the local moment step. -/
theorem strong_le_generated {H : Submodule ℝ SmoothField} (hH : H ≤ (strong 1).comap (realize 1))
    (hs : LocallySaturating H) : strong 1 ≤ generated H := by
  obtain ⟨z,r,hp,_,hl⟩ := hs
  obtain ⟨_,hc,hr⟩ := generated_admissible H
  have hz := generated_mean hH
  obtain ⟨O,ho,hn,h⟩ := local_sources hc hr hz (z := z) hp hl
  intro v hv
  obtain ⟨u,hu,hμ,rfl⟩ := (mem_strong_iff _ _).mp hv
  exact AdjointPropagation.all_directions hc (preserves hr hz) hz ho hn h _ hu hμ

theorem saturation_iff_dense {H : Submodule ℝ SmoothField} (hH : H ≤ (strong 1).comap (realize 1)) :
    LocallySaturating H ↔ generated H = (strong 1).topologicalClosure := by
  refine ⟨fun hs => le_antisymm (generated_le_phase hH) ?_,fun he => local_of_strong ?_⟩
  · exact closure_minimal (s := (strong 1 : Set H1)) (t := (generated H : Set H1))
      (strong_le_generated hH hs) (generated_admissible H).2.1
  · rw [he]
    exact (strong 1).le_topologicalClosure

end Planar.TorusCriterion
