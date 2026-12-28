module
public import SingleControl.TransportBridgeUnit
public import SingleControl.ListScalingData

/-! # Passage from viscosity one to arbitrary positive viscosity -/

@[expose] public noncomputable section
namespace SingleControl.TransportBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

variable {Q : Scalar Ω →L[ℝ] Scalar Ω} [CompactSpace K] [T2Space K]
  {B : K → ℝ → ℝ} {J : Set ℝ}

open SingleControl.Reflection.Scaling

omit [CompactSpace K] [T2Space K] in
theorem Prior.rescale (h : Prior T a B) (hν : 0 < ν) :
    Prior (ν*T) (ν*a) (fun k => amplitude ν⁻¹ (B k)) := by
  refine ⟨shrink hν h.background,?_⟩
  intro k t ht
  have ht' : a < ν⁻¹*t := by
    rw [← div_eq_inv_mul]
    exact (lt_div_iff₀' hν).mpr ht
  rw [amplitude,h.off k _ ht',mul_zero]

theorem amplitude_add (ν : ℝ) (α β : ℝ → ℝ) :
    amplitude ν (α+β) = amplitude ν α + amplitude ν β := by
  funext t
  simp only [amplitude,Pi.add_apply,mul_add]

omit [CompactSpace K] [T2Space K] in
theorem Response.scale (hν : 0 < ν) (hT : 0 < T)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T))
    {R : C(Drive Ω T,Drive Ω (ν*T))}
    (hR : ∀ (f : Drive Ω T) (G : ℝ → H Ω), ⇑f =ᵐ[time T] G →
      ⇑(R f) =ᵐ[time (ν*T)] reduced ν G)
    {Z : C(K,Scalar Ω)}
    (h : Response dom p φ 1 (ν*T) (ν⁻¹ • X) (R.comp F) B Z) :
    Response dom p φ ν T X F (fun k => amplitude ν (B k)) (ν • Z) := by
  intro k G hg
  have hv := h k _ (hR _ G hg)
  rw [ContinuousMap.smul_apply,map_smul]
  exact physical_ends (x := (X k).val) hν hT hv

theorem Short.viscosity (h : Short dom c Y φ Q L) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : Prior T a B) :
    ∃ β, Window a T L η β ∧ ∃ V Z : C(K,Scalar Ω),
      Response dom p φ ν T X F B V ∧
      Response dom p φ ν T X F (fun k => B k + β) Z ∧
      ∀ k, ‖Z k - Q (V k)‖ < ε := by
  have hT := ha.trans_lt ht
  obtain ⟨R,hR⟩ := reduced_drive Ω hν hT
  obtain ⟨β,hβ,V,Z,hV,hZ,hc⟩ := h.compare hY hφ hne (mul_nonneg hν.le ha)
    (mul_lt_mul_of_pos_left ht hν) hη (div_pos he hν) (ν⁻¹ • X) (R.comp F) (hB.rescale hν)
  refine ⟨amplitude ν β,hβ.scale hν,ν • V,ν • Z,?_,?_,?_⟩
  · simpa only [undo hν] using hV.scale hν hT X F hR
  · simpa only [amplitude_add,undo hν] using hZ.scale hν hT X F hR
  intro k
  rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,map_smul,← smul_sub,norm_smul,
    Real.norm_of_nonneg hν.le]
  exact (lt_div_iff₀' hν).mp (hc k)

end SingleControl.TransportBridge
