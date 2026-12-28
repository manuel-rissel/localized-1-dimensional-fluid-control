module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.WallEvolution.Correction

/-! # Transport with a constant force in the return space -/

@[expose] public noncomputable section
namespace Planar.Interior.WallEvolution
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage
variable {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s t a b S ε δ : ℝ}
  {v u z w : X Ω} {D V W : Data Ω} {E : Submodule ℝ (X Ω)}

theorem curl_state (dom : Domain Ω Γ) (D : Data Ω) :
    curl Ω (state dom D) = D.1 := curl_reconstruction _ _

theorem state_linear (dom : Domain Ω Γ) (B D : Data Ω) (c : ℝ) :
    state dom (B+c • D) = state dom B + c • state dom D := by
  simp only [state,Prod.fst_add,Prod.smul_fst,map_add,map_smul]

def Preserves (dom : Domain Ω Γ) (Y : Motion Ω) (S : ℝ) (E : Submodule ℝ (X Ω)) :=
  ∀ t ∈ Icc 0 S, ∀ v ∈ E, ∀ z, Response dom Y t S v z → z ∈ E

theorem preserves (hy : Driven dom Y D S) (hS : 0 < S)
    (hr : Returns.Stable (rule dom) E) (h₀ : state dom (Y.q 0) ∈ E)
    (h₁ : state dom (Y.q S) ∈ E) (hf : state dom D ∈ E) :
    Preserves dom Y S E := by
  intro t ht v hv z hz
  rw [← (graph hy.rich ht).mp hz]
  exact hr _ _ _ _ ⟨S,hS,Y,D,hy,t,ht,rfl,rfl,rfl,rfl⟩ h₀ h₁ hf v hv

/-- Test the terminal value against an annihilator of E. The constant
forcing is removed on each subinterval. Its image at the terminal time
belongs to E by the return property. -/
theorem functional_bound (h : Rich dom Y S) (hr : Preserves dom Y S E)
    (ha : 0 < a) (hy : BoundedBy Y 0 S a) (hs : s ∈ Icc 0 S)
    (hD : D ∈ valid dom) (hd : state dom D ∈ E)
    (φ : X Ω →L[ℝ] ℝ) (hφ : ∀ v ∈ E, φ v = 0)
    (hε : 0 < ε) (hi : state dom (P.q s) ∈ E)
    (hp : ∀ r ∈ Icc s S, P.q r ∈ valid dom ∧
      ‖defect 0 (Y.q r) (P.q r) (P.r r) + D.1‖ < ε) :
    |φ (state dom (P.q S))| ≤ ‖φ.comp (reconstruction dom.curl_bijective).toContinuousLinearMap‖ *
      price S a * (ε+ε) * (S-s) := by
  classical
  let L := φ.comp (reconstruction dom.curl_bijective).toContinuousLinearMap
  have hL (v : X Ω) : L (curl Ω v) = φ v := by
    change φ (reconstruction dom.curl_bijective (curl Ω v)) = _
    rw [reconstruction_curl]
  let f := fun t : ℝ => if ht : t ∈ Icc 0 S then φ (evolution h ht (state dom (P.q t))) else 0
  have hf (t : ℝ) (ht : t ∈ Icc 0 S) : f t = φ (evolution h ht (state dom (P.q t))) :=
    dite_eq_left ht
  obtain ⟨d,hd',he⟩ := corrected hD hε hp
  have h₀ : f s = 0 := (hf s hs).trans (hφ _ (hr s hs _ hi _ (response h hs _)))
  have h₁ : f S = φ (state dom (P.q S)) := by
    rw [hf S (right_mem_Icc.mpr (hs.1.trans hs.2)),terminal h (hs.1.trans hs.2)]
  rw [← h₁,← Real.norm_eq_abs,← dist_zero_left,← h₀]
  apply accumulate hs.2 hd'
  intro b c hb hbc hc hd''
  have hb' : b ∈ Icc 0 S := ⟨hs.1.trans hb,hbc.le.trans hc⟩
  have hc' : c ∈ Icc 0 S := ⟨hb'.1.trans hbc.le,hc⟩
  let u := state dom ((remove P D b).q c)
  let v := state dom (P.q b)
  have hu : φ (evolution h hc' u) = f c := by
    rw [hf c hc']
    change φ (evolution h hc' (state dom (P.q c + (b-c) • D))) = _
    rw [state_linear,map_add,map_smul,map_add,map_smul,
      hφ _ (hr c hc' _ hd _ (response h hc' _)),smul_zero,add_zero]
  have he' : ((remove P D b).q b).1 = curl Ω v := by
    change (P.q b).1 + (b-b) • D.1 = curl Ω (state dom (P.q b))
    rw [sub_self,zero_smul,add_zero,curl_state]
  have hdist := bridge hy ha hb'.1 hbc hc (add_pos hε hε) (he _ _ hb hbc hc hd'')
    (response h hb' v) (response h hc' u) he' (curl_state dom _).symm
  rw [hf b hb',← hu,← hL,← hL]
  rw [dist_eq_norm,← map_sub]
  refine (L.le_opNorm _).trans ?_
  rw [← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left hdist (norm_nonneg L)).trans_eq (by dsimp [L]; ring)

/-- An inhomogeneous analogue of the return property for a fixed
constant source. Arbitrarily small residuals suffice. -/
theorem forced_return (h : Rich dom Y S) (hr : Preserves dom Y S E)
    (hc : IsClosed (E : Set (X Ω))) (hs : s ∈ Icc 0 S)
    (hD : D ∈ valid dom) (hd : state dom D ∈ E)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ P : Motion Ω, state dom (P.q s) ∈ E ∧
      (∀ r ∈ Icc s S, P.q r ∈ valid dom ∧
        ‖defect 0 (Y.q r) (P.q r) (P.r r) + D.1‖ < ε) ∧
      dist (P.q S).1 (curl Ω z) ≤ ε) : z ∈ E := by
  choose P hP he hd' using fun n => hp _ (radius_pos n)
  have ht : Tendsto (fun n => ((P n).q S).1) atTop (𝓝 (curl Ω z)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hd' radius_limit)
  have hz : Tendsto (fun n => state dom ((P n).q S)) atTop (𝓝 z) := by
    simpa only [Function.comp_def,reconstruction_curl,state] using
      ((reconstruction dom.curl_bijective).continuous.tendsto _).comp ht
  obtain ⟨a,ha,hy⟩ := exists_bound Y 0 S
  apply (FlowAnalysis.Separation.mem_iff_all_annihilators_vanish E hc z).mpr
  intro φ hφ
  let M := ‖φ.comp (reconstruction dom.curl_bijective).toContinuousLinearMap‖ * price S a
  have hi := (((radius_limit.add radius_limit).const_mul M).mul_const (S-s))
  have hh := le_of_tendsto_of_tendsto' (((φ.continuous.tendsto _).comp hz).abs) hi
    (fun n => functional_bound h hr ha hy hs hD hd φ hφ (radius_pos n) (hP n) (he n))
  simpa using hh

end Planar.Interior.WallEvolution
