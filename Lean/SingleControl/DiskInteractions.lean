module
public import SingleControl.DiskMoves

/-!
# Differences of translates

A common half-plane determines a third centre for each pair. Subtracting
the corresponding steady copy from both fields recovers the interaction
without requiring that the original copy be disjoint from the whole disk.
-/
@[expose] public noncomputable section
namespace SingleControl.Disk
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Shifts Metric TwoDisk
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1500000
variable {Ω Γ O B : Set Plane} {m n y d q α β w : ℂ} {b R L κ η ρ r : ℝ}
  {A M C v : Plane → Plane} {E : Submodule ℝ (Plane → Plane)}
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm

variable {x p z : Plane}

/-- A unit normal to a common closed half-plane containing two vectors. -/
theorem half_plane (x y : ℂ) :
    ∃ n : ℂ, ‖n‖ = 1 ∧ x.re*n.re+x.im*n.im ≤ 0 ∧ y.re*n.re+y.im*n.im ≤ 0 := by
  have hm : ∃ m : ℂ, m ≠ 0 ∧ x.re*m.re+x.im*m.im = 0 := by
    by_cases hx : x = 0
    · exact ⟨1,one_ne_zero,by simp [hx]⟩
    exact ⟨Complex.I*x,mul_ne_zero Complex.I_ne_zero hx,by simp; ring⟩
  obtain ⟨m,hm,he⟩ := hm
  let n := ‖m‖⁻¹ • m
  have hn : ‖n‖ = 1 := by
    rw [show n = ‖m‖⁻¹ • m from rfl,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)
  have hx : x.re*n.re+x.im*n.im = 0 := by
    simp only [n,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    linear_combination ‖m‖⁻¹ * he
  rcases le_total (y.re*n.re+y.im*n.im) 0 with h|h
  · exact ⟨n,hn,hx.le,h⟩
  · exact ⟨-n,by rwa [norm_neg],by simp; linarith,by simp; linarith⟩

theorem distant_centre (x y z : ℂ) (hr : 0 < r) (hrρ : r < ρ) :
    ∃ a : ℂ, ‖a-z‖ < 3*ρ ∧ r+r ≤ ‖x-a‖ ∧ r+r ≤ ‖y-a‖ := by
  obtain ⟨n,hn,hx,hy⟩ := half_plane (x-z) (y-z)
  let d := 5*ρ/2
  have hd : 0 < d := by unfold d; linarith
  have hnorm : ‖d • n‖ = d := by rw [norm_smul,hn,Real.norm_of_nonneg hd.le,mul_one]
  have far (w : ℂ) (hw : (w-z).re*n.re+(w-z).im*n.im ≤ 0) : r+r ≤ ‖w-(z+d • n)‖ := by
    rw [← sub_sub]
    suffices he : ‖d • n‖ ≤ ‖w-z-d • n‖ by rw [hnorm] at he; unfold d at he; linarith
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm,
      Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] at hw ⊢
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le hw, sq_nonneg (w.re-z.re),
      sq_nonneg (w.im-z.im)]
  exact ⟨z+d • n,by rw [add_sub_cancel_left,hnorm]; unfold d; linarith,far x hx,far y hy⟩

open Passage Moments WallEvolution
open scoped ContDiff
variable {P : (Plane → ℝ) → Prop}

/-- Common translates imply all pairwise interactions in the chart. -/
theorem pairs
    (hint : ∀ u v, Supported O u → Supported O v → Steady u → u ∈ E → v ∈ E → P (mixed u v))
    (hr : 0 < r) (hrρ : r < ρ) (hz : disk z (4*ρ) ⊆ O)
    (hC : Supported (disk p r) C) (hn : C ≠ 0) (hs : Steady C)
    (ht : ∀ x ∈ disk z (3*ρ), relocate p x C - C ∈ E) :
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
    obtain ⟨a,ha,hxa,hya⟩ := distant_centre (ℭ x) (ℭ y) (ℭ z) hr hrρ
    have ha' : χ a ∈ disk z (3*ρ) := by
      rw [mem_disk (by linarith : 0 < 3*ρ),dist_eq_norm,
        ContinuousLinearEquiv.symm_apply_apply]
      exact ha
    have ha'' := (moved_inside hr hrρ hC ha').mono hz
    have hdx : Disjoint (disk x r) (disk (χ a) r) := by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using disjoint_disks hr hr hxa
    have hdy : Disjoint (disk y r) (disk (χ a) r) := by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using disjoint_disks hr hr hya
    have ht' (w : Plane) (hw : w ∈ disk z (3*ρ)) : relocate p w C - relocate p (χ a) C ∈ E := by
      simpa only [sub_sub_sub_cancel_right] using E.sub_mem (ht w hw) (ht _ ha')
    have hd₁ := hdx.mono (hC.relocate x).inside (hC.relocate (χ a)).inside
    have hd₂ := hdy.mono (hC.relocate y).inside (hC.relocate (χ a)).inside
    have hs' := hs.relocate p (χ a)
    have h := hint _ _ ((hu.mono hz).sub ha'') ((hv.mono hz).sub ha'')
      ((hs.relocate p x).sub hs' hd₁) (ht' x hx) (ht' y hy)
    rw [mixed_sub hs' hd₁ hd₂] at h
    rw [← mixed_fields,field_move hf,field_move hf,he]
    exact h

variable {dom : Domain Ω Γ} {V : Submodule ℝ (X Ω)} {u : Plane → Plane}

/-- Bounded-domain conclusion in the local saturation formulation. -/
theorem local_wall
    (hc : IsClosed (V : Set (X Ω))) (hi : Interacts dom V)
    (hr : 0 < r) (hrρ : r < ρ) (hz : disk z (4*ρ) ⊆ Ω)
    (hC : Supported (disk p r) C) (hn : C ≠ 0) (hs : Steady C)
    (ht : ∀ x ∈ disk z (3*ρ), relocate p x C - C ∈ wall V) :
    LocalConvections V (disk z (ρ-r)) := by
  obtain ⟨k,hk,hkc,hkn,hkb,hpair⟩ := pairs
    (fun _ _ => wall_interacts hi) hr hrρ hz hC hn hs ht
  have hd' : 0 < ρ-r := by linarith
  have hD := (subdisk_same hd' (show ρ-r ≤ 4*ρ by linarith)).trans hz
  apply (lemma_6_1 dom hd' hD hc).mpr
  exact localCurls_of_interactions dom (disk_open _ _) (disk_preconnected _ _)
    (disk_nonempty _ hd') hD hc (local_interaction dom hc hr hrρ hD hk hkc hkn hkb hpair)

/-- Differences of translates, bounded domains. The interaction is specified by its curl,
which uniquely determines the solenoidal tangent velocity. -/
theorem wall_pairs
    (hc : IsClosed (V : Set (X Ω))) (hi : Interacts dom V)
    (hr : 0 < r) (hrρ : r < ρ) (hz : disk z (4*ρ) ⊆ Ω)
    (hC : Supported (disk p r) C) (hn : C ≠ 0) (hs : Steady C)
    (ht : ∀ x ∈ disk z (3*ρ), relocate p x C - C ∈ wall V)
    (hu : Supported (disk z (ρ-r)) u) (hv : Supported (disk z (ρ-r)) v) :
    hasCurl V (mixed u v) :=
  local_mixed (sub_pos.mpr hrρ) (local_wall hc hi hr hrρ hz hC hn hs ht)
    hu.smooth hu.compact hu.inside hu.sol hv.smooth hv.compact hv.inside hv.sol

end SingleControl.Disk
