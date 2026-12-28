module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FiniteControls.Reach
public import ScalarForcing.Reduction
public import ScalarForcing.Mixed

/-! # Pulse and free-evolution estimates for a finite family -/

@[expose] public noncomputable section
namespace Planar.FiniteControls
open Set Filter MeasureTheory FlowAnalysis ControlFoundations
open ControlFoundations.Registry
open RealSmoothSobolev (SmoothField realize smooth periodic)
open ControlFoundations.PhysicalObservations (representativeField realization strong)
open ControlFoundations.ForcedEvolution (phase)
open ControlFoundations.ForcedReach (FreeEndpoint)
attribute [local irreducible] TorusSobolev.HasOrder
open scoped Topology InnerProductSpace ContDiff
variable {ι : Type} [Fintype ι]
set_option maxHeartbeats 1500000

open PhysicalPhaseSpace ControlFoundations.ForcedSpace ControlFoundations.Families
open ControlFoundations.PhysicalObservations (mem_strong_iff realization_realize toL2_representativeField)
variable {G : ι → C(Torus, Registry.Plane)} {ν T : ℝ} {m : ℕ} {f : ℝ → L2}
  {K : Type*} [TopologicalSpace K]

def Embeds (W : C(Torus, Registry.Plane)) (G : ι → C(Torus, Registry.Plane)) : Prop :=
  ∀ S : ℝ, ∀ c : Fin 2 → ℝ → ℝ, Admissible S c →
    ∃ d : ι → ℝ → ℝ, Signals S d ∧ ∀ f, totalForce f (fun _ => W) c = total f G d

theorem zero_embeds (G : ι → C(Torus, Registry.Plane)) :
    Embeds (representativeField 0) G := by
  have hz : toL2 (representativeField 0) = 0 := by
    rw [toL2_representativeField,← realization_realize 0,map_zero,map_zero]
  intro S c hc
  refine ⟨0, fun _ => ⟨contDiff_const, HasCompactSupport.zero, by simp⟩,?_⟩
  intro f
  funext t
  simp [totalForce,forcing,total,hz]

theorem index_embeds (G : ι → C(Torus, Registry.Plane)) (i : ι) : Embeds (G i) G := by
  classical
  intro S c hc
  let d : ι → ℝ → ℝ := fun j => if j = i then c 0 + c 1 else 0
  refine ⟨d,?_,?_⟩
  · intro j
    by_cases h : j = i
    · rw [show d j = c 0 + c 1 from ite_eq_left h]
      exact ⟨(hc 0).1.add (hc 1).1,(hc 0).2.1.add (hc 1).2.1,
        (tsupport_add _ _).trans (union_subset (hc 0).2.2 (hc 1).2.2)⟩
    rw [show d j = 0 from ite_eq_right h]
    exact ⟨contDiff_const,HasCompactSupport.zero,by simp⟩
  · intro f
    funext t
    rw [ScalarForcing.collapse,total,Finset.sum_eq_single i]
    · simp [d]
    · intro j _ h
      simp [d,h]
    · simp

variable {W : C(Torus,Registry.Plane)} (he : FreeEndpoint m ν T f)

theorem Embeds.reaches (h : Embeds W G) {a b : ℝ} {U V : C(K,phase m)}
    (hr : (ForcedReach.evolution K (fun _ => W) m ν T f he).reaches a b U V) :
    (evolution K G m ν T f he).reaches a b U V := by
  refine ⟨hr.1,fun p => ?_⟩
  obtain ⟨c,hc,u,hu,hy⟩ := hr.2 p
  obtain ⟨d,hd,hf⟩ := h _ c hc
  rw [hf] at hu
  exact ⟨d,hd,u,hu,hy⟩

theorem Embeds.relates [CompactSpace K] (h : Embeds W G) {U V : C(K,phase m)}
    (hr : (ForcedReach.evolution K (fun _ => W) m ν T f he).Relates U V) :
    (evolution K G m ν T f he).Relates U V := by
  intro ε hε
  obtain ⟨δ,hδ,hr⟩ := hr ε hε
  refine ⟨δ,hδ,?_⟩
  intro a b ha hb hab hlen X hx
  obtain ⟨Y,hy,hY⟩ := hr a b ha hb hab hlen X hx
  exact ⟨Y,h.reaches he hy,hY⟩

variable [CompactSpace K]

/-- The free comparison does not use any of the control directions. -/
theorem model (K : Type*) [TopologicalSpace K] [CompactSpace K]
    (hm : 1 ≤ m) (hν : 0 < ν) (hT : 0 < T) (hf : ∃ F, ForceCost.Approx m T f F)
    (G : ι → C(Torus,Registry.Plane)) (D : SmoothFreeEvolution.Data (ν/period^2)) :
    Model (evolution K G m ν T f he) (div_pos hν (sq_pos_of_pos period_pos)) D
      (ForceCost.Q m f (ForcedStability.forceCost m (ν/period^2))) := by
  have H := FullControl.model K hm hν hT hf he (fun _ => 0) (fun _ => solenoidalFields.zero_mem) D
  have h := zero_embeds G
  refine ⟨fun U => h.relates he (H.idle U),H.mono,H.cont,H.real,?_⟩
  intro M hM a Δ ha hΔ hb U
  obtain ⟨V,hs,hv⟩ := H.free M hM a Δ ha hΔ hb U
  refine ⟨V,?_,hv⟩
  intro η hη
  obtain ⟨t,ht,hl,Y,hy,hY⟩ := hs η hη
  exact ⟨t,ht,hl,Y,h.reaches he hy,hY⟩

theorem index_mem (hm : 1 ≤ m) (hν : 0 < ν) (hf : ∃ F, ForceCost.Approx m T f F)
    (hid : ∀ U, (evolution K G m ν T f he).Relates U U) (i : ι)
    {g : SmoothField} (hg : g ∈ solenoidalFields)
    (hz : PhysicalMean.physicalMean g = 0) (hi : G i = representativeField g) :
    realize m g ∈ ambient (evolution K G m ν T f he) hid := by
  let d : strong m := ⟨realize m g,(mem_strong_iff _ _).mpr ⟨g,hg,hz,rfl⟩⟩
  apply (mem_ambient_iff _ hid d).mpr
  intro U a
  have h := index_embeds G i
  rw [hi] at h
  apply h.relates he
  apply ForcedPulse.available_span hm hν hf he (fun _ => g) (fun _ => hg) d _ U a
  exact PhysicalActuatorCoefficients.realize_mem m _ g
    (Submodule.subset_span ⟨0,rfl⟩)

end Planar.FiniteControls
