module
public import SingleControl.Theorems.ScalesTail
public import SingleControl.InteriorBridgeBounded

/-! # Corollary 5.5 in the bounded-domain velocity quotient -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Scales
open Set Filter MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial Planar Planar.Interior Shifts TwoDisk
open SingleControl.InteriorBridge.Scales (Annuli FiniteRank Many bounded_rank)
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A velocity and its chart representative have the same physical values. -/
def wallPairs (Ω : Set Plane) : Submodule ℝ ((Plane → Plane) × X Ω) where
  carrier := {p | ⇑(val Ω p.2) =ᵐ[volume.restrict Ω] vectorEquiv ∘ p.1}
  zero_mem' := by
    change ⇑(val Ω 0) =ᵐ[volume.restrict Ω] vectorEquiv ∘ (0 : Plane → Plane)
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero Vec 2 (volume.restrict Ω)] with x hx
    exact hx.trans (by simp)
  add_mem' := by
    rintro ⟨u,v⟩ ⟨w,z⟩ he hf
    change ⇑(val Ω (v+z)) =ᵐ[volume.restrict Ω] vectorEquiv ∘ (u+w)
    rw [map_add]
    filter_upwards [Lp.coeFn_add (val Ω v) (val Ω z),he,hf] with x hx he' hf'
    simp only [hx,Pi.add_apply,Function.comp_apply,map_add]
    exact congrArg₂ (· + ·) he' hf'
  smul_mem' := by
    rintro a ⟨u,v⟩ he
    change ⇑(val Ω (a • v)) =ᵐ[volume.restrict Ω] vectorEquiv ∘ (a • u)
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul a (val Ω v),he] with x hx he'
    simp only [hx,Pi.smul_apply,Function.comp_apply,map_smul]
    exact congrArg (a • ·) he'

theorem wall_kernel (dom : Domain Ω Γ) (j : X Ω →L[ℝ] V) (E : Submodule ℝ V)
    (u : Plane → Plane) (v : X Ω) (h : (u,v) ∈ wallPairs Ω) :
    (wall (E.comap j.toLinearMap)).mkQ u = 0 ↔ (E.mkQ.comp j.toLinearMap) v = 0 := by
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
    Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  change ⇑(val Ω v) =ᵐ[volume.restrict Ω] vectorEquiv ∘ u at h
  refine ⟨?_,fun hv => ⟨v,hv,h⟩⟩
  rintro ⟨w,hw,he⟩
  rw [show v = w from val_injective dom.isOpen (Lp.ext (h.trans he.symm))]
  exact hw

/-- Rank of compactly supported stream tests in the velocity quotient. -/
def BoundedRank (dom : Domain Ω Γ) (j : X Ω →L[ℝ] V) (E : Submodule ℝ V) : Prop :=
  ∃ p ρ, 0 < ρ ∧ closure (disk p ρ) ⊆ Ω ∧
    FiniteDimensional ℝ (Submodule.span ℝ
      (Set.range fun f : Tests (disk p ρ) => E.mkQ (j (vortex dom f.val 0))))

/-- At each good centre one may choose a separate cutoff and dimension.
Beyond that cutoff the closed testing disks are interior to the domain. -/
def BoundedMany (dom : Domain Ω Γ) (j : X Ω →L[ℝ] V) (E : Submodule ℝ V)
    (a : Annuli) : Prop :=
  ¬ IsMeagre {y ∈ Ω | ∃ N : ℕ, (∀ i ≥ N, closure (disk y (a.R i)) ⊆ Ω) ∧
    FiniteDimensional ℝ (Submodule.span ℝ
      ((fun i => E.mkQ (j (vortex dom (a.ψ i) y))) '' Ici N))}

theorem bounded_test_iff (dom : Domain Ω Γ) (j : X Ω →L[ℝ] V) (E : Submodule ℝ V)
    {D : Set Plane} (hD : D ⊆ Ω) :
    FiniteDimensional ℝ (Submodule.span ℝ
      ((wall (E.comap j.toLinearMap)).mkQ '' InteriorBridge.Scales.Streams D)) ↔
    FiniteDimensional ℝ (Submodule.span ℝ
      (Set.range fun f : Tests D => E.mkQ (j (vortex dom f.val 0)))) := by
  rw [← test_image,← image_univ]
  apply rank_iff (wallPairs Ω) _ _ (wall_kernel dom j E)
    (fun f : Tests D => Extension.field f.val) (fun f => vortex dom f.val 0)
  rintro ⟨f,hf,hc,hs⟩ _
  have he : move f 0 = f := by funext t; simp [move]
  have ha := vortex_ae dom (z := 0) hf hc (by rw [he]; exact hs.trans hD)
  rw [he] at ha
  exact ha

theorem bounded_rank_iff (dom : Domain Ω Γ) (j : X Ω →L[ℝ] V) (E : Submodule ℝ V) :
    FiniteRank Ω (wall (E.comap j.toLinearMap)) ↔ BoundedRank dom j E := by
  constructor
  · rintro ⟨p,ρ,hρ,hD,h⟩
    exact ⟨p,ρ,hρ,hD,(bounded_test_iff dom j E (subset_closure.trans hD)).mp h⟩
  · rintro ⟨p,ρ,hρ,hD,h⟩
    exact ⟨p,ρ,hρ,hD,(bounded_test_iff dom j E (subset_closure.trans hD)).mpr h⟩

theorem bounded_many_iff (dom : Domain Ω Γ) (j : X Ω →L[ℝ] V) (E : Submodule ℝ V)
    (a : Annuli) :
    Many Ω (wall (E.comap j.toLinearMap)) a ↔ BoundedMany dom j E a := by
  unfold Many BoundedMany
  apply iff_of_eq
  congr 2
  ext y
  refine and_congr_right fun hy => ?_
  have hf := fits a dom.isOpen hy
  refine (tail_iff (wallPairs Ω) _ _ (wall_kernel dom j E) (a.field y)
    (fun i => vortex dom (a.ψ i) y) ?_).trans (tail_iff_safe _ hf)
  filter_upwards [hf] with i hi
  exact vortex_ae dom (a.smooth i) (a.compact i)
    ((stream_fits a y i).trans (subset_closure.trans hi))

/-- Both criteria in the physical quotient for each bounded-domain return space. -/
theorem bounded (dom : Domain Ω Γ) (j : X Ω →L[ℝ] V) (k : Energy.Forcing)
    (H : Set (X Ω)) (a : Annuli) :
    let E := Energy.space dom j k H
    (Energy.Local j E ↔ BoundedRank dom j E) ∧
    (Energy.Local j E ↔ BoundedMany dom j E a) := by
  obtain ⟨hr,hm⟩ := bounded_rank dom j k H a
  exact ⟨hr.trans (bounded_rank_iff dom j _),hm.trans (bounded_many_iff dom j _ a)⟩

end SingleControl.Theorems.Scales
