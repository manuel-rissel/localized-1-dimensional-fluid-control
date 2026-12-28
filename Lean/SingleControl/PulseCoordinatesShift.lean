module
public import SingleControl.PulseCoordinatesWeights

/-! # Displacement expansion in the chosen generators -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseData.Coordinates
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.ImpulseGeneral
open scoped ContDiff Topology

variable {Ω Γ A : Set Plane} {η : Type} [Fintype η] {W : η → Plane → Plane}
    {V : Plane → Plane} {ξ : Plane → ℝ}

theorem directional_mem (dom : Domain Ω Γ) (hξ : ContDiff ℝ ∞ ξ)
    (hv : ContinuousOn V (closure Ω)) :
    MemLp (fun x => fderiv ℝ ξ x (V x)) 2 (volume.restrict Ω) :=
  ((hξ.continuous_fderiv (by simp)).continuousOn.clm_apply hv).memLp_of_subset_isCompact
    dom.bounded.isCompact_closure dom.isOpen.measurableSet subset_closure

def directional (dom : Domain Ω Γ) (hξ : ContDiff ℝ ∞ ξ)
    (hv : ContinuousOn V (closure Ω)) : Scalar Ω := (directional_mem dom hξ hv).toLp _

theorem directional_ae (dom : Domain Ω Γ) (hξ : ContDiff ℝ ∞ ξ)
    (hv : ContinuousOn V (closure Ω)) :
    ⇑(directional dom hξ hv) =ᵐ[volume.restrict Ω] fun x => fderiv ℝ ξ x (V x) :=
  (directional_mem dom hξ hv).coeFn_toLp

theorem sum_directional (dom : Domain Ω Γ) (hξ : ContDiff ℝ ∞ ξ)
    (hW : ∀ j, ContinuousOn (W j) (closure Ω)) {U : H Ω} (w : η → ℝ)
    (hw : (∑ j, w j • samples dom hW j) = U) :
    ⇑(∑ j, w j • directional dom hξ (hW j) : Scalar Ω) =ᵐ[volume.restrict Ω]
      fun x => fderiv ℝ ξ x (vectorEquiv.symm (U x)) := by
  filter_upwards [sum_ae (fun j => directional_ae dom hξ (hW j)) w,
    field_ae dom hW w hw] with x he hx
  simp only [he,hx,map_sum,map_smul]

variable {κ : ℕ → Type} {m : ℕ} {h : ℕ → ℝ}
    {U : ∀ n, κ n × Fin m → H (interior A)}
    {S : ∀ n, κ n × Fin m → Set Plane} {F : ∀ n, κ n × Fin m → Plane → Plane}

/-- Uniform little-o in spatial L² for each fixed smooth Dirichlet test,
stated directly in the displacement field without choosing coordinates. -/
def TestExpansion (A : Set Plane) (h : ℕ → ℝ)
    (U : ∀ n, κ n × Fin m → H (interior A))
    (S : ∀ n, κ n × Fin m → Set Plane) (F : ∀ n, κ n × Fin m → Plane → Plane) : Prop :=
  ∀ ξ : Plane → ℝ, ContDiff ℝ ∞ ξ → (∀ x ∈ frontier A, ξ x = 0) →
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 ≤ ε n ∧ ∀ i,
      ∃ r : Scalar (interior A), ‖r‖ ≤ h n * ε n ∧
        Motion.testShift (S n i) (F n i) ξ =ᵐ[volume.restrict (interior A)] fun x =>
          h n * fderiv ℝ ξ x (vectorEquiv.symm (U n i x)) + r x

theorem expansion (dom : Domain (interior A) Γ)
    (hW : ∀ j, ContinuousOn (W j) (closure (interior A)))
    (w : ∀ n, η → κ n × Fin m → ℝ)
    (hw : ∀ n i, (∑ j, w n j i • samples dom hW j) = U n i)
    (hh : ∀ n, 0 < h n) (hs : TestExpansion A h U S F) :
    Expansion A h (fields dom hW) w S F := by
  intro ξ hξ h₀
  obtain ⟨ε,hε,he⟩ := hs ξ hξ h₀
  let d (j : η) := directional dom hξ (hW j)
  refine ⟨d,ε,fun j => directional_ae dom hξ (hW j),hε,?_⟩
  filter_upwards [he] with n hn
  refine ⟨hn.1,fun i => ?_⟩
  obtain ⟨r,hr,hr'⟩ := hn.2 i
  refine ⟨(h n)⁻¹ • r,?_,?_⟩
  · rw [norm_smul,norm_inv,Real.norm_of_nonneg (hh n).le,inv_mul_le_iff₀ (hh n)]
    exact hr
  filter_upwards [hr',sum_directional dom hξ hW (fun j => w n j i) (hw n i),
    Lp.coeFn_add (∑ j, w n j i • d j) ((h n)⁻¹ • r),
    Lp.coeFn_smul (h n)⁻¹ r] with x hx hd ha hm
  rw [hx,ha,Pi.add_apply,hm,Pi.smul_apply,smul_eq_mul,mul_add,mul_inv_cancel_left₀ (hh n).ne']
  exact congrArg (fun b => h n * b + r x) hd.symm

end SingleControl.ImpulseData.Coordinates
