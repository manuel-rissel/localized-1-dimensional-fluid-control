module
public import SingleControl.InteriorFamilies
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Nonlinear observations on a neighbourhood of the target

For the bounded interior profile, the endpoint can be required to lie in the
domain of the observation. The first result takes an observation whose source
is literally that domain. The second uses the usual Mathlib C¹ convention.
-/

@[expose] public noncomputable section
namespace SingleControl.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff Asymptotics

variable {Ω ω₀ : Set Plane} {a : ℝ} {z : Plane}

/-- An observation defined only on U. Its derivative D at the target is
expressed by the first-order remainder on the subtype. Continuity on U and
differentiability at this one point already suffice. -/
theorem interior_nonlinear_subtype (d : SmoothDomain Ω) (hsub : ω₀ ⊆ Ω)
    (ha : 0 < a) (hω : ClosedDisk z (3*a) ⊆ ω₀)
    {ν T b ε : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (hbt : b < T) (hε : 0 < ε)
    {x : H Ω} (hx : Orthogonal Ω x) {F : ℝ → H Ω}
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    {k : ℕ} {U : Set (X Ω)} (v : U) (hU : U ∈ 𝓝 (v : X Ω))
    (G : U → EuclideanSpace ℝ (Fin k)) (hc : Continuous G)
    {D : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hd : (fun y : U => G y - G v - D (y.val - v.val)) =o[𝓝 v] (fun y : U => y.val - v.val))
    (hs : Function.Surjective D) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ y : U, Solves Ω ν T x (fun t => F t + α t • field Ω ha z) y.val ∧
        ‖y.val - v.val‖ < ε ∧ G y = G v := by
  -- A local extension lets us use the ambient derivative. All matched
  -- endpoints will lie in a ball contained in U.
  let g : X Ω → EuclideanSpace ℝ (Fin k) := Function.extend Subtype.val G (fun _ => G v)
  have hg (y : U) : g y.val = G y := Subtype.val_injective.extend_apply G _ y
  have hgU : ContinuousOn g U := by
    rw [continuousOn_iff_continuous_domRestrict, show U.domRestrict g = G from funext hg]
    exact hc
  have hc' : ∀ᶠ y in 𝓝 v.val, ContinuousAt g y :=
    (eventually_mem_nhds_iff.mpr hU).mono fun _ hy => hgU.continuousAt hy
  have hd' : HasFDerivAt g D v.val := by
    have hm : map (fun y : U => y.val) (𝓝 v) = 𝓝 v.val :=
      (map_nhds_subtype_val v).trans (nhdsWithin_eq_nhds.mpr hU)
    rw [hasFDerivAt_iff_isLittleO, ← hm, Asymptotics.isLittleO_map]
    simpa only [Function.comp_def, hg] using hd
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨α, hα, hk, ht, y, hy, he, hgy⟩ :=
    interior_nonlinear d hsub ha hω hν hb hbt hx hf hc' hd' hs (lt_min hε hr)
  obtain ⟨hε', hr'⟩ := lt_min_iff.mp he
  have hmem : y ∈ U := hball (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
  exact ⟨α, hα, hk, ht, ⟨y, hmem⟩, hy, hε', (hg ⟨y, hmem⟩).symm.trans (hgy.trans (hg v))⟩

/-- The nonlinear conclusion of Theorem 2.1, including domain membership and
support in any prescribed terminal interval. G is only required to be C¹ on U. -/
theorem interior_nonlinear_on (d : SmoothDomain Ω) (hsub : ω₀ ⊆ Ω)
    (ha : 0 < a) (hω : ClosedDisk z (3*a) ⊆ ω₀)
    {ν T b ε : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (hbt : b < T) (hε : 0 < ε)
    {x : H Ω} (hx : Orthogonal Ω x) {F : ℝ → H Ω}
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    {k : ℕ} (G : X Ω → EuclideanSpace ℝ (Fin k)) (v : X Ω)
    {U : Set (X Ω)} (hU : U ∈ 𝓝 v) (hG : ContDiffOn ℝ 1 G U)
    (hs : Function.Surjective (fderiv ℝ G v)) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ y : X Ω, Solves Ω ν T x (fun t => F t + α t • field Ω ha z) y ∧
        y ∈ U ∧ ‖y - v‖ < ε ∧ G y = G v := by
  let v' : U := ⟨v, mem_of_mem_nhds hU⟩
  have hd := (hG.differentiableOn_one.differentiableAt hU).hasFDerivAt
  have ht : Tendsto (fun y : U => y.val) (𝓝 v') (𝓝 v) :=
    continuous_subtype_val.tendsto v'
  obtain ⟨α, hα, hk, hw, y, hy, he, hgy⟩ :=
    interior_nonlinear_subtype d hsub ha hω hν hb hbt hε hx hf v' hU (U.domRestrict G)
      hG.continuousOn.domRestrict (hd.isLittleO.comp_tendsto ht) hs
  exact ⟨α, hα, hk, hw, y.val, hy, y.property, he, hgy⟩

end SingleControl.Interior
