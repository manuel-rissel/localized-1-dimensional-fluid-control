module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.ContinuousControls.Free
public import Planar.ContinuousControls.Pulse

/-! # Continuously parametrised jumps for arbitrary finite families

Duplicating one actuator in the direct two-component pulse is harmless.
The two time coefficients add, including all their time derivatives.
The zero actuator gives the idle relation even for an empty index type.
-/
@[expose] public noncomputable section
namespace Planar.ContinuousControls
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (SmoothField realize)
open ControlFoundations.PhysicalObservations (representativeField realization strong mem_strong_iff
  realization_realize toL2_representativeField)
open ControlFoundations.ForcedEvolution (phase)
open ControlFoundations.ForcedReach (FreeEndpoint)
open PhysicalPhaseSpace ControlFoundations.ForcedSpace ControlFoundations.Families
open Planar.FiniteControls (Signals total)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1200000
variable {ι : Type} [Fintype ι] {G : ι → C(Torus, Registry.Plane)} {ν T : ℝ}
  {m : ℕ} {f : ℝ → L2} {K : Type*} [TopologicalSpace K]

def Embeds (K : Type*) [TopologicalSpace K] (W : C(Torus,Registry.Plane))
    (G : ι → C(Torus,Registry.Plane)) : Prop :=
  ∀ S : ℝ, ∀ c : K → Fin 2 → ℝ → ℝ, (∀ p, Signals S (c p)) → CommonSupport S c →
    (∀ i n, Continuous (fun z : K × ℝ => iteratedDeriv n (c z.1 i) z.2)) →
    ∃ d : K → ι → ℝ → ℝ, (∀ p, Signals S (d p)) ∧ CommonSupport S d ∧
      (∀ i n, Continuous (fun z : K × ℝ => iteratedDeriv n (d z.1 i) z.2)) ∧
      ∀ p f, total f (fun _ => W) (c p) = total f G (d p)

theorem zero_embeds (G : ι → C(Torus, Registry.Plane)) :
    Embeds K (representativeField 0) G := by
  have hz : toL2 (representativeField 0) = 0 := by
    rw [toL2_representativeField,← realization_realize 0,map_zero,map_zero]
  intro S c _ _ _
  refine ⟨fun _ => 0,fun _ _ => ⟨contDiff_const,HasCompactSupport.zero,by simp⟩,
    CommonSupport.zero _,?_,?_⟩
  · intro i n
    have hh : ContDiff ℝ ∞ (0 : ℝ → ℝ) := contDiff_const
    exact (hh.continuous_iteratedDeriv n (by simp)).comp continuous_snd
  intro p f
  funext t
  simp [total,hz]

theorem index_embeds (G : ι → C(Torus, Registry.Plane)) (i : ι) :
    Embeds K (G i) G := by
  classical
  intro S c hc hs hj
  let d : K → ι → ℝ → ℝ := fun p j => if j = i then c p 0 + c p 1 else 0
  refine ⟨d,?_,?_,?_,?_⟩
  · intro p j
    by_cases h : j = i
    · rw [show d p j = c p 0 + c p 1 from ite_eq_left h]
      exact ⟨(hc p 0).1.add (hc p 1).1,(hc p 0).2.1.add (hc p 1).2.1,
        (tsupport_add _ _).trans (union_subset (hc p 0).2.2 (hc p 1).2.2)⟩
    rw [show d p j = 0 from ite_eq_right h]
    exact ⟨contDiff_const,HasCompactSupport.zero,by simp⟩
  · obtain ⟨B,hB,hsub,hc'⟩ := hs
    refine ⟨B,hB,hsub,?_⟩
    intro p j
    by_cases h : j = i
    · rw [show d p j = c p 0 + c p 1 from ite_eq_left h]
      exact (tsupport_add _ _).trans (union_subset (hc' p 0) (hc' p 1))
    simp only [d,ite_eq_right h,tsupport_zero,empty_subset]
  · intro j n
    by_cases h : j = i
    · simp only [d,ite_eq_left h]
      apply ((hj 0 n).add (hj 1 n)).congr
      rintro ⟨p,t⟩
      have h₀ : ContDiff ℝ n (c p 0) := (hc p 0).1.of_le (by simp)
      have h₁ : ContDiff ℝ n (c p 1) := (hc p 1).1.of_le (by simp)
      exact (iteratedDeriv_add (h₀.contDiffAt (x := t)) h₁.contDiffAt).symm
    simp only [d,ite_eq_right h]
    have hh : ContDiff ℝ ∞ (0 : ℝ → ℝ) := contDiff_const
    exact (hh.continuous_iteratedDeriv n (by simp)).comp continuous_snd
  intro p f
  funext t
  rw [total,total,Finset.sum_eq_single i]
  · simp [d,Fin.sum_univ_two,add_smul]
  · intro j _ h
    simp [d,h]
  · simp

variable (he : FreeEndpoint m ν T f) [CompactSpace K]

theorem Embeds.relates {W : C(Torus,Registry.Plane)} (h : Embeds K W G) {U V : C(K,phase m)}
    (hr : (evolution K (fun _ : Fin 2 => W) m ν T f he).Relates U V) :
    (evolution K G m ν T f he).Relates U V := by
  intro ε hε
  obtain ⟨δ,hδ,hr⟩ := hr ε hε
  refine ⟨δ,hδ,?_⟩
  intro a b ha hb hab hlen X hx
  obtain ⟨Y,⟨h₀,c,hc,hsc,hj,hy⟩,hY⟩ := hr a b ha hb hab hlen X hx
  obtain ⟨d,hd,hsd,hk,hf⟩ := h _ c hc hsc hj
  refine ⟨Y,⟨h₀,d,hd,hsd,hk,?_⟩,hY⟩
  intro p
  obtain ⟨u,hu,ht⟩ := hy p
  rw [hf] at hu
  exact ⟨u,hu,ht⟩

theorem model (K : Type*) [TopologicalSpace K] [CompactSpace K]
    (hm : 1 ≤ m) (hν : 0 < ν) (hT : 0 < T) (hf : ∃ F, ForceCost.Approx m T f F)
    (G : ι → C(Torus,Registry.Plane)) (D : SmoothFreeEvolution.Data (ν/period^2)) :
    Model (evolution K G m ν T f he) (div_pos hν (sq_pos_of_pos period_pos)) D
      (ForceCost.Q m f (ForcedStability.forceCost m (ν/period^2))) := by
  have H := FullControl.model K hm hν hT hf he (fun _ => 0) (fun _ => solenoidalFields.zero_mem) D
  obtain ⟨F,hF⟩ := hf
  refine ⟨?_,H.mono,H.cont,H.real,comparison_of_approximation m hm hν hF K G he D⟩
  intro U
  exact (zero_embeds (K := K) G).relates he
    (idle hm hν ⟨F,hF⟩ he (fun _ => 0) (fun _ => solenoidalFields.zero_mem) U)

theorem index_mem (hm : 1 ≤ m) (hν : 0 < ν) (hf : ∃ F, ForceCost.Approx m T f F)
    (hid : ∀ U, (evolution K G m ν T f he).Relates U U) (i : ι)
    {g : SmoothField} (hg : g ∈ solenoidalFields)
    (hz : PhysicalMean.physicalMean g = 0) (hi : G i = representativeField g) :
    realize m g ∈ ambient (evolution K G m ν T f he) hid := by
  let d : strong m := ⟨realize m g,(mem_strong_iff _ _).mpr ⟨g,hg,hz,rfl⟩⟩
  apply (mem_ambient_iff _ hid d).mpr
  intro U a
  have h := index_embeds (K := K) G i
  rw [hi] at h
  apply h.relates he
  apply available_span hm hν hf he (fun _ => g) (fun _ => hg) d _ U a
  exact PhysicalActuatorCoefficients.realize_mem m _ g (Submodule.subset_span ⟨0,rfl⟩)

end Planar.ContinuousControls
