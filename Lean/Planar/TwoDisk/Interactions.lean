module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Transport
public import Planar.TwoDisk.Velocity
public import Planar.TwoDisk.Translates

/-! # Interactions of translates, the mixed interaction argument -/

@[expose] public noncomputable section
namespace Planar.Interior.TwoDisk
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts Moments Metric
open FlowAnalysis.PhysicalStress (divergence clm_apply_coordinates)
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
variable {u v : Plane → Plane} {f g : Plane → ℝ} {c p z : Plane} {r b ρ R L : ℝ}
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)
open FlowAnalysis.GlobalVectorCalculus (planarCurl_contDiff planarCurl_tsupport_subset)
variable {O B : Set Plane} {a t s : ℝ}
open Passage WallEvolution
variable {dom : Domain Ω Γ} {E : Submodule ℝ (X Ω)} {V W : Data Ω}
local notation "μ" => volume.restrict Ω

variable {A : Submodule ℝ (Plane → Plane)} {P : (Plane → ℝ) → Prop} {C : Plane → Plane}

/-- Eliminate the common steady field before taking local limits. This step
takes place in one chart, so it applies to either type of domain. -/
theorem pairs_of_differences
    (hint : ∀ u v, Supported O u → Supported O v → Steady u → u ∈ A → v ∈ A → P (mixed u v))
    (hr : 0 < r) (hrρ : r < ρ) (hp : disk p r ⊆ O) (hz : disk z (4*ρ) ⊆ O)
    (hC : Supported (disk p r) C) (hn : C ≠ 0) (hs : Steady C)
    (hd : Disjoint (tsupport C) (disk z (4*ρ)))
    (ht : ∀ x ∈ disk z (3*ρ), relocate p x C - C ∈ A) :
    ∃ k : Plane → ℝ, ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧ k ≠ 0 ∧
      (∀ x ∈ tsupport k, Profile.sq x ≤ r^2) ∧
      ∀ x ∈ disk z (3*ρ), ∀ y ∈ disk z (3*ρ), P (bracket (move k x) (move k y)) := by
  obtain ⟨f,hf,hfc,hfs,he⟩ := stream hC.smooth hC.compact hC.sol hr hC.inside
  refine ⟨move f (-p),move_smooth hf _,move_compact hfc _,?_,?_,?_⟩
  · intro h
    apply hn
    have h' : f = 0 := by
      funext x
      simpa [move,sub_eq_add_neg,add_assoc] using congrFun h (x-p)
    rw [← he,h']
    funext x
    simp [Extension.field]
  · intro x hx
    have hm : x- -p ∈ tsupport f :=
      tsupport_comp_subset_preimage f (continuous_id.sub continuous_const) hx
    have h : Profile.sq (x- -p-p) < r^2 := hfs hm
    simpa using h.le
  · intro x hx y hy
    have hu := moved_inside hr hrρ hC hx
    have hv := moved_inside hr hrρ hC hy
    have hd₁ := hd.symm.mono_left hu.inside
    have hd₂ := hd.symm.mono_left hv.inside
    have h := hint _ _ ((hu.mono hz).sub (hC.mono hp)) ((hv.mono hz).sub (hC.mono hp))
      ((hs.relocate p x).sub hs hd₁) (ht x hx) (ht y hy)
    rw [mixed_sub hs hd₁ hd₂] at h
    rw [← mixed_fields,field_move hf,field_move hf,he]
    exact h

/-- Bounded-domain conclusion in the local saturation formulation. -/
theorem local_of_differences
    (hc : IsClosed (E : Set (X Ω))) (hi : Interacts dom E)
    (hr : 0 < r) (hrρ : r < ρ) (hp : disk p r ⊆ Ω) (hz : disk z (4*ρ) ⊆ Ω)
    (hC : Supported (disk p r) C) (hn : C ≠ 0) (hs : Steady C)
    (hd : Disjoint (tsupport C) (disk z (4*ρ)))
    (ht : ∀ x ∈ disk z (3*ρ), relocate p x C - C ∈ wall E) :
    LocalConvections E (disk z (ρ-r)) := by
  obtain ⟨k,hk,hkc,hkn,hkb,hpair⟩ := pairs_of_differences
    (fun _ _ => wall_interacts hi) hr hrρ hp hz hC hn hs hd ht
  have hd' : 0 < ρ-r := by linarith
  have hD := (subdisk_same hd' (show ρ-r ≤ 4*ρ by linarith)).trans hz
  apply (lemma_6_1 dom hd' hD hc).mpr
  exact localCurls_of_interactions dom (disk_open _ _) (disk_preconnected _ _)
    (disk_nonempty _ hd') hD hc (local_interaction dom hc hr hrρ hD hk hkc hkn hkb hpair)

/-- The mixed interaction argument, bounded domains. The interaction is specified by its curl,
which uniquely determines the solenoidal tangent velocity. -/
theorem mixed_local_interactions
    (hc : IsClosed (E : Set (X Ω))) (hi : Interacts dom E)
    (hr : 0 < r) (hrρ : r < ρ) (hp : disk p r ⊆ Ω) (hz : disk z (4*ρ) ⊆ Ω)
    (hC : Supported (disk p r) C) (hn : C ≠ 0) (hs : Steady C)
    (hd : Disjoint (tsupport C) (disk z (4*ρ)))
    (ht : ∀ x ∈ disk z (3*ρ), relocate p x C - C ∈ wall E)
    (hu : Supported (disk z (ρ-r)) u) (hv : Supported (disk z (ρ-r)) v) :
    hasCurl E (mixed u v) :=
  local_mixed (sub_pos.mpr hrρ) (local_of_differences hc hi hr hrρ hp hz hC hn hs hd ht)
    hu.smooth hu.compact hu.inside hu.sol hv.smooth hv.compact hv.inside hv.sol

end Planar.Interior.TwoDisk
