module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.FreeTime
public import ControlFoundations.SmoothFamilySpace
public import ControlFoundations.SmoothFamilyWord
public import FlowAnalysis.PhysicalSplitStates

/-!
# Realizing a finite mesh of free flows and instantaneous jumps

Each ideal step of length Δ is replaced by a free flow of length t < Δ
followed by a control of length Δ − t. The time t is chosen near Δ on
the entire compact family. The necessary accuracy of the preceding steps
is chosen after t has been fixed.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.FamilyReplacement

open Set Metric FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalForcedReference PhysicalSplitStates SmoothFamily Families
open PhysicalObservations (strong)
open FamilyPhysical (state direction)

attribute [local irreducible] TorusSobolev.HasOrder

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {ν T Δ : ℝ} {m : ℕ} {g : Fin 2 → SmoothField}

set_option maxHeartbeats 500000 in
/-- A continuous jump taking values in the available subspace is
implementable as a whole family. Compactness gives the finite sum
of available directions with continuous scalar amplitudes. -/
theorem jump_relates [T2Space K] (e : Evolution C(K,smoothStates m))
    (hid : ∀ U, e.Relates U U) (W : C(K,smoothStates m))
    (hW : ∀ p, (W p).val ∈ ambient e hid) (U : C(K,smoothStates m)) :
    e.Relates U (U+W) := by
  let M := availableSubmodule e hid
  let d : K → strong m := fun p => ⟨(W p).val,(W p).property,momentum_zero (hW p)⟩
  have hc : Continuous d := (continuous_subtype_val.comp W.continuous).subtype_mk _
  have hd : ∀ p, d p ∈ M := fun p => (mem_ambient_iff e hid (d p)).mp (hW p)
  let D : C(K,M) := ⟨fun p => ⟨d p,hd p⟩,hc.subtype_mk hd⟩
  let j : M →L[ℝ] smoothStates m := (direction m).comp M.subtypeL
  have hdir : ∀ y ∈ (univ : Set M), ∀ V : C(K,smoothStates m), ∀ a : C(K,ℝ),
      e.Relates V (V + a • ContinuousMap.const K (j y)) := by
    intro y _ V a
    exact (show Available e y.val from y.property) V a
  have he : (ContinuousLinearMap.compLeftContinuous ℝ K j) D = W := by
    ext1 p
    rfl
  simpa only [he] using relates_add_of_dense_image e hid j univ dense_univ hdir U D

/-- Closure at a specified time in the norm of the entire family. -/
def Approximates (ν : ℝ) (g : Fin 2 → SmoothField) (L : ℝ)
    (X Y : C(K,smoothStates m)) : Prop :=
  ∀ ε > 0, ∃ U : C(K,smoothStates m),
    (∀ p, Reach m ν g L (X p) (U p)) ∧ dist U Y < ε

theorem approximates_zero (hν : 0 < ν) (g : Fin 2 → SmoothField)
    (X : C(K,smoothStates m)) : Approximates ν g 0 X X := by
  intro ε hε
  refine ⟨X,?_,by simpa using hε⟩
  intro p
  obtain ⟨v,hv,he⟩ := (mem_smoothStates_iff m _).mp (X p).property
  have h : state m v hv = X p := Subtype.ext he
  have h' : FamilyPhysical.freeState hν m v hv 0 = X p := by
    apply Subtype.ext
    let D := ConstructedSmoothEvolution.freeData ν hν
    change realize m (D.curve v 0) = _
    rwa [D.initial]
  simpa only [h,h'] using free hν m g (le_refl (0:ℝ)) v hv

omit [CompactSpace K] in
private theorem slice {I X : Type*} [TopologicalSpace I] [TopologicalSpace X]
    {f : K × I → X} (hf : Continuous f) (i : I) :
    Continuous (fun p => f (p,i)) :=
  hf.comp (continuous_id.prodMk continuous_const)

private def curry {I X : Type*} [TopologicalSpace I] [TopologicalSpace X]
    (f : I × K → X) (hf : Continuous f) (i : I) : C(K,X) :=
  ⟨fun p => f (i,p),hf.comp (continuous_const.prodMk continuous_id)⟩

omit [CompactSpace K] in
private theorem curry_cont {I X : Type*} [TopologicalSpace I] [TopologicalSpace X]
    {f : I × K → X} (hf : Continuous f) : Continuous (curry f hf) :=
  ContinuousMap.continuous_of_continuous_uncurry (curry f hf) hf

set_option maxHeartbeats 600000 in
theorem jump_family [T2Space K] (e : Evolution C(K,smoothStates m))
    (hid : ∀ U, e.Relates U U) (v : K → Reference ν T)
    (hf : Continuous (fun z : K × Icc (0:ℝ) T => realize m (field (v z.1).force z.2)))
    (hforce : ∀ t ∈ Icc (0:ℝ) T, ∀ p, projection (m:ℝ)
      (realize m (field (v p).force t)) ∈ ambient e hid)
    (k : ℕ) (ht : (k:ℝ)*Δ ∈ Icc (0:ℝ) T) :
    ∃ W : C(K,smoothStates m), (∀ p, (W p).val = jump (v p).force m Δ k) ∧
      ∀ U, e.Relates U (U+W) := by
  let t : Icc (0:ℝ) T := ⟨(k:ℝ)*Δ,ht⟩
  have hc : Continuous (fun p => jump (v p).force m Δ k) := by
    simp only [jump_eq]
    have hfield := slice hf t
    exact ((projection (m:ℝ)).continuous.comp hfield).const_smul Δ
  let W : C(K,smoothStates m) :=
    ⟨fun p => state m (jumpField (v p).force Δ k) (jumpField_divergence _ _ _),
      Topology.IsInducing.subtypeVal.continuous_iff.mpr hc⟩
  refine ⟨W,fun _ => rfl,jump_relates e hid W ?_⟩
  intro p
  change jump (v p).force m Δ k ∈ ambient e hid
  rw [jump_eq]
  exact (ambient e hid).smul_mem Δ (hforce _ ht p)

set_option maxHeartbeats 650000 in
/-- A small common reduction of the free interval changes its ideal
terminal family by arbitrarily little. -/
theorem shorten (hν : 0 < ν) (hm : 4 ≤ m) (g : Fin 2 → SmoothField)
    (hΔ : 0 < Δ) (Y Z : C(K,smoothStates m)) (v : K → SmoothField)
    (hv : ∀ p, v p ∈ solenoidalFields)
    (hY : ∀ p, (Y p).val = realize m (v p))
    (hZ : ∀ p, (Z p).val =
      realize m ((ConstructedSmoothEvolution.freeData ν hν).curve (v p) Δ))
    (η : ℝ) (hη : 0 < η) :
    ∃ t, 0 < t ∧ t < Δ ∧ Δ - t < η ∧
      ∃ F : C(K,smoothStates m) → C(K,smoothStates m), Continuous F ∧
        (∀ U p, Reach m ν g t (U p) (F U p)) ∧ dist (F Y) Z < η := by
  let D := ConstructedSmoothEvolution.freeData ν hν
  have hc : Continuous (fun p => realize m (v p)) :=
    (continuous_subtype_val.comp Y.continuous).congr hY
  have hj := FreeTime.continuous hν m hm v hv hc Δ hΔ
  have hA := curry_cont hj
  let top : Ioc (0:ℝ) Δ := ⟨Δ,hΔ,le_rfl⟩
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp (hA.continuousAt (x := top)) η hη
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hΔ (lt_min hη hδ))
  rw [lt_min_iff,lt_min_iff] at hs'
  let t : Ioc (0:ℝ) Δ := ⟨Δ-s,sub_pos.mpr hs'.1,sub_le_self _ hs.le⟩
  have ht : (t:ℝ) < Δ := sub_lt_self _ hs
  have ht' : dist t top < δ := by
    change dist (Δ-s) Δ < δ
    rw [Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hs]
    exact hs'.2.2
  have h := (ContinuousMap.dist_lt_iff hη).mp (hclose ht')
  obtain ⟨F,hF,hr,he⟩ := free_family K hν t.property.1.le m g
  refine ⟨t,t.property.1,ht,?_,F,hF,hr,(ContinuousMap.dist_lt_iff hη).mpr ?_⟩
  · change Δ - (Δ-s) < η
    rw [sub_sub_cancel]
    exact hs'.2.1
  · intro p
    change dist (F Y p).val (Z p).val < η
    rw [he Y p _ (hv p) (hY p),hZ]
    exact h p

set_option maxHeartbeats 550000 in
/-- Implement a step at exact time Δ by approximating the previous
family at the accuracy required for the shortened free evolution. -/
theorem implement_step (hν : 0 < ν) (hm : 4 ≤ m)
    {L : ℝ} (hΔ : 0 < Δ) (hΔT : Δ ≤ T)
    {X Y Z W : C(K,smoothStates m)} (hXY : Approximates ν g L X Y)
    (v : K → SmoothField) (hv : ∀ p, v p ∈ solenoidalFields)
    (hY : ∀ p, (Y p).val = realize m (v p))
    (hZ : ∀ p, (Z p).val =
      realize m ((ConstructedSmoothEvolution.freeData ν hν).curve (v p) Δ))
    (hjump : (evolution K hν m g T).Relates Z W) :
    Approximates ν g (L+Δ) X W := by
  intro ε hε
  obtain ⟨ρ,hρ,hshift⟩ := hjump ε hε
  obtain ⟨t,ht,htΔ,htρ,F,hF,hfree,hnear⟩ :=
    shorten hν hm g hΔ Y Z v hv hY hZ (ρ/2) (half_pos hρ)
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := Y))
    (ρ/2) (half_pos hρ)
  obtain ⟨V,hV,hδV⟩ := hXY δ hδ
  have harr : dist (F V) Z < ρ :=
    (dist_triangle _ _ _).trans_lt ((add_lt_add (hclose hδV) hnear).trans_eq (add_halves _))
  obtain ⟨U,hU,herr⟩ := hshift 0 (Δ-t) le_rfl ((sub_le_self _ ht.le).trans hΔT)
    (sub_pos.mpr htΔ) (by rw [sub_zero]; exact htρ.trans (half_lt_self hρ)) (F V) harr
  refine ⟨U,?_,herr⟩
  intro p
  have h := ((hV p).append (hfree V p)).append (hU p)
  rwa [show L + t + (Δ-t-0) = L + Δ by ring] at h

end ControlFoundations.FamilyReplacement
