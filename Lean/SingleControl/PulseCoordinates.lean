module
public import SingleControl.PulseCoordinatesMoments
public import SingleControl.PulseCoordinatesSampling

/-! # Fixed spatial coordinates for the first pulse moment -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseData.Coordinates
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough (time)
open SingleControl.ImpulseGeneral (Cells Expansion)
open SingleControl.Pulse (Slot)
open SingleControl.Pulse.Cartesian.Flux (times)
open scoped Topology

variable {Ω Γ A : Set Plane} {η : Type} [Fintype η] {T : ℝ} {m : ℕ}

section OneMesh

variable {κ : Type} {p : κ × Fin m → Slot} {h : ℝ}

/-- The first cell moment in the ambient velocity space, with the
displacement fields themselves and the integrals of the slot controls. -/
def FirstIdentity (c : Cells T h p) (σ : κ × Fin m → ℝ → ℝ)
    (Y : H Ω) (U : κ × Fin m → H Ω) (G : Lp (H Ω) 2 (time T)) : Prop :=
  ∀ᵐ t ∂time T,
    (∀ k, t ∈ c.interval k → h • G t = ∑ i : Fin m,
      ((∫ r in times (p (k,i)).stop (p (k,i)).r, σ (k,i) r) • Y + h • U (k,i))) ∧
    ((∀ k, t ∉ c.interval k) → G t = 0)

theorem FirstIdentity.coordinates {c : Cells T h p} {σ : κ × Fin m → ℝ → ℝ}
    {Y : H Ω} {U : κ × Fin m → H Ω} {G : Lp (H Ω) 2 (time T)}
    (h₁ : FirstIdentity c σ Y U G) (Z : η → H Ω) (w : η → κ × Fin m → ℝ)
    (hw : ∀ i, (∑ j, w j i • Z j) = U i) : CellIdentity c σ Y Z w G := by
  filter_upwards [h₁] with t ht
  refine ⟨fun k hk => (ht.1 k hk).trans ?_,ht.2⟩
  exact Finset.sum_congr rfl fun i _ => by rw [hw]

end OneMesh

variable {κ : ℕ → Type} [∀ n, Fintype (κ n)] {p : ∀ n, κ n × Fin m → Slot}
  {h : ℕ → ℝ} {Y : H (interior A)} {V : Plane → Plane} {W : η → Plane → Plane}
  {U : ∀ n, κ n × Fin m → H (interior A)}
  {S : ∀ n, κ n × Fin m → Set Plane} {F : ∀ n, κ n × Fin m → Plane → Plane}
  {G : ℕ → Lp (H (interior A)) 2 (time T)} {G₀ : Lp (H (interior A)) 2 (time T)}
  {R : ℝ}

set_option maxHeartbeats 650000 in
/-- Given a bounded family of displacements in a fixed span, its
test expansion, and the converging physical first moment, construct the
multipliers, bounded weights and strongly convergent coordinate paths.
The ambient limit is recovered by the isometric inclusion. -/
theorem realize (dom : Domain (interior A) Γ)
    (hV : ContinuousOn V (closure (interior A)))
    (hY : ⇑Y =ᵐ[volume.restrict (interior A)] fun x => vector (V x))
    (hW : ∀ j, ContinuousOn (W j) (closure (interior A)))
    (c : ∀ n, Cells T (h n) (p n)) (σ : ∀ n, κ n × Fin m → ℝ → ℝ)
    (hu : ∀ n i, U n i ∈ Submodule.span ℝ (range (samples dom hW)))
    (hb : ∀ n i, ‖U n i‖ ≤ R)
    (hs : TestExpansion A h U S F)
    (hm : ∀ n, FirstIdentity (c n) (σ n) Y (U n) (G n)) (hl : Tendsto G atTop (𝓝 G₀)) :
    let Z := samples dom hW
    let E := space Y Z
    let M := fields dom hW
    let y := normal Y Z
    let e := generator Y Z
    ∃ (w : ∀ n, η → κ n × Fin m → ℝ) (C : ℝ) (v : ℕ → Lp E 2 (time T)) (z : Lp E 2 (time T)),
      0 ≤ C ∧ (∀ n j i, |w n j i| ≤ C) ∧ Expansion A h M w S F ∧
      Regular E.subtype ∧ E.subtype y = Y ∧
      (∀ j, ⇑(E.subtype (e j)) =ᵐ[volume.restrict (interior A)] fun x => vector (M.value j x)) ∧
      (∀ n, ∀ᵐ t ∂time T, v n t = drift (c n) (σ n) y e (w n) t) ∧
      Tendsto v atTop (𝓝 z) ∧ paths E T z = G₀ ∧ (∀ n, paths E T (v n) = G n) ∧
      (∀ n i, (∑ j, w n j i • Z j) = U n i) ∧ M.value = W := by
  dsimp only
  let Z := samples dom hW
  obtain ⟨w,C,hC,hw,hz⟩ := bounded_weights Z U hu hb
  have he (n) := (hm n).coordinates Z (w n) (hz n)
  obtain ⟨z,h₀,ht⟩ := cell_limit c σ Y Z w he hl
  refine ⟨w,C,fun n => velocity (c n) (σ n) (normal Y Z) (generator Y Z) (w n),z,hC,hw,
    expansion dom hW w hz (fun n => (c n).step) hs,regular dom hV hY hW,
    normal_value Y Z,values dom Y hW,fun n => first _ _ _ _ _,ht,h₀,fun n => ?_,hz,rfl⟩
  exact (velocity_paths _ _ _ _ _).trans ((cell_identity_iff _ _ _ _ _ _).mp (he n)).symm

end SingleControl.ImpulseData.Coordinates

namespace SingleControl.ImpulseData
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.ImpulseGeneral (Fields)
open SingleControl.ImpulseData.Coordinates (space samples normal generator fields)

variable {Ω Γ : Set Plane} {η : Type} [Fintype η] {Y : H Ω}
    {V : Plane → Plane} {W : η → Plane → Plane}

/-- The coordinate data alone require only continuity on the compact
closure. The inclusion is the canonical linear map of the actual span. -/
theorem coordinates (dom : Domain Ω Γ) (hv : ContinuousOn V (closure Ω))
    (hy : ⇑Y =ᵐ[volume.restrict Ω] fun x => vector (V x))
    (hw : ∀ j, ContinuousOn (W j) (closure Ω)) :
    ∃ (S : Submodule ℝ (H Ω)) (D : Fields Ω η) (y : S) (e : η → S),
      S = Submodule.span ℝ (insert Y (range (samples dom hw))) ∧
      FiniteDimensional ℝ S ∧ Function.Injective S.subtype ∧ D.value = W ∧
      Regular S.subtype ∧ S.subtype y = Y ∧
      ∀ j, ⇑(S.subtype (e j)) =ᵐ[volume.restrict Ω] fun x => vector (D.value j x) := by
  let Z := samples dom hw
  exact ⟨space Y Z,fields dom hw,normal Y Z,generator Y Z,rfl,inferInstance,
    Subtype.val_injective,rfl,Coordinates.regular dom hv hy hw,rfl,Coordinates.values dom Y hw⟩

end SingleControl.ImpulseData
