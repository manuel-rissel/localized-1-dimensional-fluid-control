module
public import SingleControl.OrbitDifferenceBoundedVariation
public import SingleControl.EnergyPath
import Mathlib.Tactic.Ring

/-! # Periodic return on a bounded domain, in either topology -/

@[expose] public noncomputable section
namespace SingleControl.OrbitDifference
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s t a b S ε δ : ℝ}
  {v u z w : X Ω} {D V W : Data Ω} {E : Submodule ℝ (X Ω)}

theorem bounded_variation (hy : Entire dom Y D) (hr : Preserves dom Y S E)
    (hp : Rich dom Y S) (hc : IsClosed (E : Set (X Ω))) (hs : s ∈ Icc 0 S)
    (hd : D ∈ valid dom) (he : state dom D ∈ E) (h₀ : state dom (Y.q 0) ∈ E)
    (hshift : BoundedShift dom E Y s) :
    state dom (Y.q (S-s)) + (S-s) • reconstruction dom.curl_bijective (Y.r S) ∈ E := by
  apply bounded_return hp hr hc hs
  intro ε hε
  have hcont : Continuous (fun b => (S-s) • average Y b S) :=
    (continuous_const (y := S-s)).smul
      ((average_continuous Y).comp (continuous_id.prodMk continuous_const))
  have hn : ∀ᶠ b : ℝ in 𝓝 0, dist ((S-s) • average Y b S) ((S-s) • Y.r S) < ε := by
    simpa only [average_zero] using (Metric.tendsto_nhds.mp
      (hcont.continuousAt (x := 0)).tendsto ε hε)
  obtain ⟨b,⟨he',hr'⟩,hb⟩ := (((hn.and (error_small Y s S hε)).filter_mono
    (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))).and eventually_mem_nhdsWithin).exists
  have hb' : b ≠ 0 := hb
  refine ⟨variation Y s b,?_,shifted_correctable hy hshift hd he hb' hr',?_⟩
  · change state dom (Y.q (s-s) + (s-s) • _) ∈ E
    rw [state_linear,sub_self,zero_smul,add_zero]
    exact h₀
  · rw [map_add,map_smul,curl_state,curl_reconstruction]
    change dist ((Y.q (S-s)).1 + (S-s) • (b⁻¹ • ((Y.q (S+b)).1 - (Y.q S).1))) _ ≤ _
    rw [average_eq Y hb',dist_add_left]
    exact he'.le

theorem bounded_step (hy : Entire dom Y D) (hr : Preserves dom Y S E)
    (hp : Rich dom Y S) (hc : IsClosed (E : Set (X Ω))) (hS : 0 < S)
    (hd : D ∈ valid dom) (he : state dom D ∈ E) (h₀ : state dom (Y.q 0) ∈ E)
    (h₁ : state dom (Y.q S) ∈ E) (hs : s ∈ Icc 0 S) (hshift : BoundedShift dom E Y s) :
    state dom (Y.q (S-s)) ∈ E := by
  have h := forced_variation hy hr hp hc (left_mem_Icc.mpr hS.le) hd he h₀ (steady_zero Y)
  rw [sub_zero] at h
  have hv : reconstruction dom.curl_bijective (Y.r S) ∈ E := by
    have h' := E.smul_mem S⁻¹ (E.sub_mem h h₁)
    rwa [add_sub_cancel_left,inv_smul_smul₀ hS.ne'] at h'
  have hh := E.sub_mem (bounded_variation hy hr hp hc hs hd he h₀ hshift) (E.smul_mem (S-s) hv)
  rwa [add_sub_cancel_right] at hh

theorem bounded_periodic (hy : Orbit dom Y D S) (hS : 0 < S)
    (hc : IsClosed (E : Set (X Ω))) (hr : Returns.Stable (rule dom) E)
    (h₀ : state dom (Y.q 0) ∈ E) (hd : state dom D ∈ E)
    (hab : a < b) (hi : Ioo a b ⊆ Ioo 0 S)
    (hshift : ∀ s ∈ Ioo a b, BoundedShift dom E Y s) (t : ℝ) : state dom (Y.q t) ∈ E := by
  refine cover_period (p := fun v => v ∈ E) hS hy.periodic hab ?_ h₀ t
  intro u s hu hs
  have h₁ : state dom ((Y.shift u).q 0) ∈ E := by simpa [Motion.shift] using hu
  have h₂ : state dom ((Y.shift u).q S) ∈ E :=
    (show state dom (Y.q u) = state dom ((Y.shift u).q S) from (hy.periodic u).symm) ▸ hu
  have h := hy.driven u
  have he := bounded_step (hy.euler.shift u) (preserves h hS hr h₁ h₂ hd) h.rich hc hS
    hy.source hd h₁ h₂ (Ioo_subset_Icc_self (hi hs)) (by
      intro t
      simp only [Motion.shift,← add_sub_assoc]
      exact hshift s hs _)
  change state dom (Y.q (u+(S-s))) ∈ E at he
  rw [show u+(S-s) = u-s+S by ring] at he
  exact (show state dom (Y.q (u-s+S)) = state dom (Y.q (u-s)) from hy.periodic (u-s)) ▸ he


end SingleControl.OrbitDifference
