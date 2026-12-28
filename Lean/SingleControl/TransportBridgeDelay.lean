module
public import SingleControl.TransportBridgeScale

/-! # Uniform strong stability after a positive free delay -/

@[expose] public noncomputable section
namespace SingleControl.TransportBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

variable [CompactSpace K]

/-- The two free motions start from the approximate and ideal velocities.
Their forces are identical during the positive delay, with arbitrary L²
representatives and independent compact variation across the family. -/
def Delayed (dom : Domain Ω Γ) (ν d ε : ℝ) (F : Drive Ω d)
    (x y : Solenoidal Ω) : Prop :=
  ∀ G : ℝ → H Ω, ⇑F =ᵐ[time d] G →
    (∃ q r, Gap ν d G x q ∧ Gap ν d G y r) ∧
    ∀ q r, Gap ν d G x q → Gap ν d G y r →
      ‖reconstruction dom.curl_bijective q - reconstruction dom.curl_bijective r‖ < ε

theorem delay_tolerance (dom : Domain Ω Γ) (hν : 0 < ν) (hd : 0 < d) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω d)) :
    ∃ δ > 0, ∀ k y, ‖y-X k‖ < δ → Delayed dom ν d ε (F k) y (X k) := by
  obtain ⟨S,hS⟩ := initial_continuous dom hν hd le_rfl
  let P : C(Data Ω d,Spatial.X Ω) := ⟨fun r => reconstruction dom.curl_bijective (S r),
    (reconstruction dom.curl_bijective).continuous.comp S.continuous⟩
  have hc : Continuous (fun k => (X k,F k)) := X.continuous.prodMk F.continuous
  have h := (isCompact_range hc).uniformContinuousAt_of_continuousAt P
    (fun _ _ => P.continuous.continuousAt) (Metric.dist_mem_uniformity he)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_uniformity_dist.mp h
  refine ⟨δ,hδ,?_⟩
  intro k y hy G hg
  have hf := (Lp.memLp (F k)).ae_eq hg
  have hf' (x : Solenoidal Ω) : Gap ν d G x (S (x,F k)) := by
    obtain ⟨u,v,hv,hq⟩ := hS (x,F k)
    obtain ⟨w,hw⟩ := energy_force u hg
    exact ⟨w,v,by rw [hw]; exact hv,hq⟩
  refine ⟨⟨_,_,hf' y,hf' (X k)⟩,?_⟩
  intro q r hq hr
  rw [hq.unique (hf' y) dom hν hd hf,hr.unique (hf' (X k)) dom hν hd hf,← dist_eq_norm,dist_comm]
  have hxy : dist (X k,F k) (y,F k) < δ := by
    rw [Prod.dist_eq,dist_self,max_lt_iff,dist_comm,dist_eq_norm]
    exact ⟨hy,hδ⟩
  exact hδ' hxy (mem_range_self k)

end SingleControl.TransportBridge
