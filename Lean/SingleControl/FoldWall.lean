module
public import SingleControl.FoldWallChange
import Planar.WallData.Normal
import Planar.Travel.Arclength
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Equality of wall flux under local overlap and global reflection -/
@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Separate SingleControl.Tied SingleControl.Reflection
open Planar.InletProof (flux flux_in flux_out)
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ D : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι} {x : Plane}

/- As in Boundary.WallDepth, the unit normal is determined locally.
Here the common source D has no global boundary regularity assumption. -/
private theorem directional {ρ : Plane → ℝ} {z : Plane} (hρ : ContDiff ℝ ∞ ρ)
    (h₀ : ρ z = 0) (v : Plane) (hv : fderiv ℝ ρ z v < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ρ (z + t • v) < 0 := by
  have hp : HasDerivAt (fun s : ℝ ↦ z + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have hd := (hρ.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  filter_upwards [hd.tendsto_slope_zero_right.eventually (eventually_lt_nhds hv),
    self_mem_nhdsWithin] with t ht ht'
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, h₀, sub_zero,
    smul_eq_mul] at ht
  exact neg_of_mul_neg_right ht (inv_nonneg.mpr (le_of_lt (show 0 < t from ht')))

private theorem unit_sign {ρ : Plane → ℝ} {z : Plane} {v : Vec}
    (hv : ⟪‖gradient ρ z‖⁻¹ • gradient ρ z,v⟫_ℝ < 0) :
    fderiv ℝ ρ z (v 0,v 1) < 0 := by
  rw [real_inner_smul_left] at hv
  have h := neg_of_mul_neg_right hv (inv_nonneg.mpr (norm_nonneg _))
  rw [← PotentialData.deriv_pair]
  simpa [PiLp.inner_apply,Fin.sum_univ_two,Transit.dot,mul_comm] using h

/-- Two outward unit normals from local defining functions agree. Otherwise
their difference points strictly inwards for one and outwards for the other. -/
private theorem outward {ρ σ : Plane → ℝ} {z : Plane} (hρ : ContDiff ℝ ∞ ρ)
    (hσ : ContDiff ℝ ∞ σ) (h₁ : ρ z = 0) (h₂ : σ z = 0)
    (hn : gradient ρ z ≠ 0) (hm : gradient σ z ≠ 0)
    (h : ∀ᶠ x in 𝓝 z, ρ x < 0 ↔ σ x < 0) :
    ‖gradient ρ z‖⁻¹ • gradient ρ z = ‖gradient σ z‖⁻¹ • gradient σ z := by
  let u := ‖gradient ρ z‖⁻¹ • gradient ρ z
  let v := ‖gradient σ z‖⁻¹ • gradient σ z
  have hu : ‖u‖ = 1 := by
    rw [show u = _ from rfl, norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have hv : ‖v‖ = 1 := by
    rw [show v = _ from rfl, norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]
  change u = v
  by_contra hn'
  have hpos := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn'))
  rw [norm_sub_sq_real,hu,hv] at hpos
  have hd : ⟪u,v-u⟫_ℝ < 0 := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,hu]
    linarith
  have hd' : ⟪v,u-v⟫_ℝ < 0 := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,hv,real_inner_comm]
    linarith
  let w : Plane := ((v-u) 0, (v-u) 1)
  have hw : fderiv ℝ ρ z w < 0 := unit_sign hd
  have hw' : fderiv ℝ σ z w > 0 := by
    have hq := unit_sign (ρ := σ) (z := z) hd'
    rw [show ((u-v) 0,(u-v) 1) = -w by rw [← neg_sub v u]; rfl,map_neg] at hq
    exact neg_lt_zero.mp hq
  have hp : HasDerivAt (fun s : ℝ ↦ z + s • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z
  have hlim : Tendsto (fun s : ℝ ↦ z + s • w) (𝓝[>] 0) (𝓝 z) := by
    simpa using hp.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hneg := directional hρ h₁ w hw
  have hpos' := directional (z := z) hσ.neg (by simp [h₂]) w (by simp [hw'])
  obtain ⟨t,ht,ht',ht''⟩ := ((hlim.eventually h).and (hneg.and hpos')).exists
  exact (neg_neg_iff_pos.mp ht'').not_ge (ht.mp ht').le


theorem Pullback.normal {f : Plane → Plane} {e : ℝ}
    (P : Pullback f e) (dom : Domain Ω Γ) (hx : f x ∈ frontier Ω)
    (hloc : ∀ᶠ y in 𝓝 x, f y ∈ Ω ↔ y ∈ D) :
    ∃ ρ : Plane → ℝ, ContDiff ℝ ∞ ρ ∧ ρ x = 0 ∧ gradient ρ x ≠ 0 ∧
      (∀ᶠ y in 𝓝 x, y ∈ D ↔ ρ y < 0) ∧
      P.A (WallDepth.wallNormal dom (f x)) = ‖gradient ρ x‖⁻¹ • gradient ρ x := by
  obtain ⟨g,hg,h₀,hn,hw⟩ := dom.smooth (f x) hx
  refine ⟨g ∘ f,hg.comp P.smooth,h₀,?_,?_,?_⟩
  · rw [P.chain hg]
    simpa only [map_zero] using P.A.injective.ne hn
  · filter_upwards [hloc,(P.smooth.continuous.tendsto x).eventually hw] with y hy hz
    exact hy.symm.trans hz
  rw [WallDepth.wallNormal_eq dom hx hg h₀ hn hw,map_smul,P.chain hg,P.A.norm_map]

theorem Pullback.flux_eq {f : Plane → Plane} {e C : ℝ}
    (P : Pullback f e) (dom : Domain Ω Γ) (p : Densities c) (hD : IsOpen D)
    (h : ∀ y ∈ D, (normalStream dom p).ψ (f y) = e * (normalStream dom p).ψ y + C)
    (hx : x ∈ closure D) (hf : f x ∈ frontier Ω) :
    ⟪P.A (WallDepth.wallNormal dom (f x)),Jgrad (normalStream dom p).ψ x⟫_ℝ =
      -onWall c (flux p) (f x) := by
  rw [← P.transfer (normalStream dom p).smooth hD h hx,
    P.A.inner_map_map,wall_flux_eq dom p hf]

/-- Matching local sides give the same physical normal flux, including on
the solid wall and at either endpoint of each gate. -/
theorem wall_flux (Q : Placement F) (C : ι → ℝ) (D : Set Plane) (hD : IsOpen D)
    (hΩ : ∀ i, MapsTo (Q.S i).act D Ω)
    (hΨ : ∀ i x, x ∈ D → (normalStream dom p).ψ ((Q.S i).act x) =
      F.e i * (normalStream dom p).ψ x + C i)
    (x : Plane) (i j : ι) (hx : x ∈ closure D)
    (hloc : ∀ᶠ y in 𝓝 x, ((Q.S i).act y ∈ Ω ↔ y ∈ D) ∧ ((Q.S j).act y ∈ Ω ↔ y ∈ D))
    (hi : (Q.S i).act x ∈ frontier Ω) (hj : (Q.S j).act x ∈ frontier Ω) :
    onWall c (flux p) ((Q.S i).act x) = onWall c (flux p) ((Q.S j).act x) := by
  have h (k : ι) (hk : (Q.S k).act x ∈ frontier Ω) :=
    (Q.S k).pullback.flux_eq dom p hD (C := C k) (by rw [Q.sign]; exact hΨ k) hx hk
  obtain ⟨ρ,hρ,h₁,hn,hw,he⟩ := (Q.S i).pullback.normal dom hi (D := D)
    (hloc.mono (fun _ h => ⟨h.1.mp,fun hy => hΩ i hy⟩))
  obtain ⟨σ,hσ,h₂,hm,hw',he'⟩ := (Q.S j).pullback.normal dom hj (D := D)
    (hloc.mono (fun _ h => ⟨h.2.mp,fun hy => hΩ j hy⟩))
  have heq := outward hρ hσ h₁ h₂ hn hm
    ((hw.and hw').mono fun _ h => h.1.symm.trans h.2)
  apply neg_injective
  rw [← h i hi,← h j hj,he,he',heq]

/-- An orientation-reversing mirror with a reflected stream preserves
both gates and the complete physical flux profile. -/
theorem mirror_geometric (dom : Domain Ω Γ) (p : Densities c) (S : Mirror) (a : ℝ)
    (hm : MapsTo S.act Ω Ω) (hΨ : ∀ x ∈ Ω,
      (normalStream dom p).ψ (S.act x) = -(normalStream dom p).ψ x + a) :
    Geometric S p 0 := by
  have hm' (y : Plane) : S.act y ∈ Ω ↔ y ∈ Ω :=
    ⟨fun h => S.act_twice y ▸ hm h,fun h => hm h⟩
  have hw {y : Plane} (hy : y ∈ frontier Ω) : S.act y ∈ frontier Ω := by
    refine ⟨hm.closure S.act_regular.continuous hy.1,?_⟩
    rw [dom.isOpen.interior_eq,hm']
    simpa only [dom.isOpen.interior_eq] using hy.2
  apply Invariant.geometric
  refine ⟨Subset.antisymm hm.image_subset (fun y hy => ⟨_,hm hy,S.act_twice y⟩),?_,?_⟩
  · intro y
    by_cases hy : y ∈ frontier Ω
    · have hp := (mirrorPullback S).flux_eq dom p dom.isOpen (C := a)
        (fun x hx => by rw [neg_one_mul]; exact hΨ x hx) hy.1 (hw hy)
      obtain ⟨ρ,hρ,h₀,hn,hs,hN⟩ := (mirrorPullback S).normal dom (hw hy)
        (Eventually.of_forall hm')
      rw [hN,← WallDepth.wallNormal_eq dom hy hρ h₀ hn hs,wall_flux_eq dom p hy] at hp
      exact (neg_injective hp).symm
    have ho {z : Plane} (hz : z ∉ frontier Ω) : z ∉ c.ξ '' Planar.ArcControl.region c := by
      rintro ⟨s,hs,rfl⟩
      exact hz (c.frontier_mem dom ((union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self) hs))
    rw [onWall_off _ (ho hy),onWall_off _ (ho (fun h => hy (S.act_twice y ▸ hw h)))]
  intro y
  simp [onWall]

end SingleControl.Fold
