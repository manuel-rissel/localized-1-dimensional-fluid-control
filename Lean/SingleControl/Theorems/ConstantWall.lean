module
public import SingleControl.Theorems.CountingWall
public import SingleControl.StationaryBounded

/-! # Constant-trajectory interaction in the bounded domain

For the lower bounds of Section 6 only the stationary part of the Euler
return rule is needed. In particular there is no condition on paths of
nonconstant velocity, even if their driving force is constant.
-/

@[expose] public noncomputable section
namespace SingleControl.Stationary
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution Shifts TwoDisk
open SingleControl.Counting
open scoped Topology

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j : X Ω →L[ℝ] V} {E : Submodule ℝ V} {k : Energy.Forcing}

/-- The forward direction of stationary invariance. The graph is taken
in the specified velocity topology. -/
def Mix (dom : Domain Ω Γ) (j : X Ω →L[ℝ] V) (E : Submodule ℝ V) : Prop :=
  ∀ U : Data Ω, ∀ hu : U ∈ valid dom,
    j (state dom U) ∈ E → j (convection dom U) ∈ E → ∀ S : ℝ, ∀ hs : 0 < S,
    ∀ x y : V, x ∈ E → (x,y) ∈ Energy.Graph j (path hu S) (left_mem_Icc.mpr hs.le) → y ∈ E

/-- Either Euler return rule implies the stationary rule. -/
theorem mix_of_stable (h : Energy.Stable dom j k E) : Mix dom j E :=
  fun _ hu he hb _ hs _ _ hx hg => forward h hu he hb hs hx hg

/-- A stationary graph carries order-one velocity data in the pullback
of the velocity subspace into that same pullback. -/
theorem Mix.response (h : Mix dom j E) {U : Data Ω} (hu : U ∈ valid dom)
    (he : state dom U ∈ E.comap j.toLinearMap) (hb : convection dom U ∈ E.comap j.toLinearMap)
    {S : ℝ} (hs : 0 < S) {v z : X Ω} (hv : v ∈ E.comap j.toLinearMap)
    (hr : Response dom (fixed U) 0 S v z) : z ∈ E.comap j.toLinearMap := by
  have hg := (graph (path hu S).rich (left_mem_Icc.mpr hs.le)).mp hr
  exact h U hu he hb S hs (j v) (j z) hv (subset_closure ⟨v,Prod.ext rfl (congrArg j hg)⟩)

/-- Tangent estimates for positive times recover the mixed clause of
the interaction rule from forward propagation alone. -/
theorem Mix.interacts (h : Mix dom j E) (hc : IsClosed (E : Set V)) :
    Interacts dom (E.comap j.toLinearMap) := by
  intro U hu he hb W hw hw'
  obtain ⟨D,hd,hd'⟩ := valid_linearized hu hw
  let R := reconstruction dom.curl_bijective
  let A := R ⁻¹' (E.comap j.toLinearMap : Set (X Ω))
  have hA : IsClosed A := (hc.preimage j.continuous).preimage R.continuous
  change linearized U W ∈ A
  rw [← hd',← hA.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let C := price 1 (2 * ‖U.2.2.1‖ + 2)
  let M := ‖linearized U D‖ + 1
  have he' : ∀ᶠ t : ℝ in 𝓝 0, C * (t * M) < ε :=
    ((continuous_const.mul (continuous_id.mul continuous_const) :
      Continuous (fun t : ℝ => C * (t*M))).tendsto 0).eventually
      (gt_mem_nhds (by simpa using hε))
  obtain ⟨t,ht,ht',ht''⟩ := (eventually_mem_nhdsWithin.and
    ((he'.and (eventually_lt_nhds zero_lt_one)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  have ht₀ : 0 < t := ht
  obtain ⟨z,hz⟩ := fixed_exists hu ht₀.le (state dom W)
  have hz' := h.response hu he hb ht₀ hw' hz
  refine ⟨t⁻¹ • (W.1 - curl Ω z),?_,?_⟩
  · change R _ ∈ E.comap j.toLinearMap
    rw [map_smul,map_sub,show R (curl Ω z) = z from reconstruction_curl _ _]
    exact (E.comap j.toLinearMap).smul_mem _ ((E.comap j.toLinearMap).sub_mem hw' hz')
  have hi := tangent_estimate hw hd hd' ht₀ ht''.le hz
  rw [dist_eq_norm,show D.1 - t⁻¹ • (W.1 - curl Ω z) =
      t⁻¹ • (curl Ω z - (W.1 - t • D.1)) by
        rw [smul_sub,smul_sub,smul_sub,inv_smul_smul₀ ht₀.ne']; abel,
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht₀),← dist_eq_norm]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi (inv_pos.mpr ht₀).le)
  change t⁻¹ * (C * (t * (t*M))) < ε
  rwa [← mul_assoc C,← mul_assoc,show t⁻¹*(C*t) = C by
    rw [mul_left_comm,inv_mul_cancel₀ ht₀.ne',mul_one]]

/-- The patch transport maps are the linearised responses along the constant
velocity `-a • u` on the unit time interval, for either sign of `a`. -/
theorem Mix.patch (h : Mix dom j E) :
    Returns.Stable (Transport.constantRule dom) (E.comap j.toLinearMap) := by
  rintro _ _ _ _ ⟨D,u,a,rfl,rfl,rfl,rfl⟩ hu _ hb v hv
  let U := (steady u a).q 0
  have he := steady_euler u a 0 (left_mem_Icc.mpr zero_le_one)
  have hp : U ∈ valid dom := he.1
  have hi : state dom U ∈ E.comap j.toLinearMap := by
    change reconstruction dom.curl_bijective ((-a) • curl Ω u.val) ∈ _
    rw [map_smul,reconstruction_curl]
    exact (E.comap j.toLinearMap).smul_mem _ hu
  have hf : convection dom U ∈ E.comap j.toLinearMap := by
    have hq : (Passage.drive u a).1 = selfAdvection U := sub_eq_zero.mp he.2.symm
    rw [convection,← hq]
    change reconstruction dom.curl_bijective ((a*a) • Tests.scalarB u u) ∈ _
    rw [map_smul,← Tests.curl_B,reconstruction_curl]
    exact (E.comap j.toLinearMap).smul_mem _ hb
  exact h.response hp hi hf zero_lt_one hv (steady_response u a v)

/-- One initial disk supplies all the scalar classes. -/
theorem Mix.rank (h : Mix dom j E) (hc : IsClosed (E : Set V)) (hl : Energy.Local j E) :
    let M := vorticities (E.comap j.toLinearMap)
    Module.Finite ℝ (Scalar Ω ⧸ M) ∧ Module.finrank ℝ (Scalar Ω ⧸ M) ≤ 4 := by
  obtain ⟨z,r,hr,hi,hloc⟩ := hl
  have ho := disk_open z r
  have hn := disk_nonempty z hr
  have hsub := subset_closure.trans hi
  have he : IsClosed ((E.comap j.toLinearMap : Submodule ℝ (X Ω)) : Set (X Ω)) :=
    hc.preimage j.continuous
  have hl' := (lemma_6_1 dom hr hsub he).mp hloc
  obtain ⟨G,hG⟩ := wallGeometry_disc dom
  exact rank_of_flows dom he ho hn hsub hl' (Tests.flowData
    ((tests_le_iff dom).mpr hl') (Tests.traceRich dom ho hn hsub hG)
    hG.flux (Tests.allValues dom ho hsub hn) (constant_paths dom _).paths h.patch)

end SingleControl.Stationary
