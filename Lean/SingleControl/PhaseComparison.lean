module
public import SingleControl.OrbitDifferenceBoundedReturn
import Mathlib.Tactic.Ring

/-! # Terminal comparison for arbitrary incoming increments modulo the return space -/

@[expose] public noncomputable section
namespace SingleControl.Phases
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution
open SingleControl.OrbitDifference
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {Y P : Motion Ω} {s t c h a S ε : ℝ}
  {E : Submodule ℝ (X Ω)}

theorem terminal_bound (h : Rich dom Y S) (hr : Preserves dom Y S E)
    (ha : 0 < a) (hy : BoundedBy Y 0 S a) (hs : s ∈ Icc 0 S)
    (φ : X Ω →L[ℝ] ℝ) (hφ : ∀ v ∈ E, φ v = 0)
    (hε : 0 < ε)
    (hp : Correctable dom E Y P s S ε) :
    |φ (state dom (P.q S) - evolution h hs (state dom (P.q s)))| ≤ ‖φ.comp (reconstruction dom.curl_bijective).toContinuousLinearMap‖ *
      price S a * ε * (S-s) := by
  classical
  let L := φ.comp (reconstruction dom.curl_bijective).toContinuousLinearMap
  have hL (v : X Ω) : L (curl Ω v) = φ v := by
    change φ (reconstruction dom.curl_bijective (curl Ω v)) = _
    rw [reconstruction_curl]
  let f := fun t : ℝ => if ht : t ∈ Icc 0 S then φ (evolution h ht (state dom (P.q t))) else 0
  have hf (t : ℝ) (ht : t ∈ Icc 0 S) : f t = φ (evolution h ht (state dom (P.q t))) :=
    dite_eq_left ht
  obtain ⟨d,hd',he⟩ := hp.uniform
  have h₁ : f S = φ (state dom (P.q S)) := by
    rw [hf S (right_mem_Icc.mpr (hs.1.trans hs.2)),terminal h (hs.1.trans hs.2)]
  rw [map_sub,← h₁,← hf s hs,← Real.norm_eq_abs,← dist_eq_norm,dist_comm]
  apply WallEvolution.accumulate hs.2 hd'
  intro b c hb hbc hc hd''
  have hb' : b ∈ Icc 0 S := ⟨hs.1.trans hb,hbc.le.trans hc⟩
  have hc' : c ∈ Icc 0 S := ⟨hb'.1.trans hbc.le,hc⟩
  obtain ⟨D,hd,hcorr⟩ := he _ _ hb hbc hc hd''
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
  have hdist := bridge hy ha hb'.1 hbc hc hε hcorr
    (response h hb' v) (response h hc' u) he' (curl_state dom _).symm
  rw [hf b hb',← hu,← hL,← hL]
  rw [dist_eq_norm,← map_sub]
  refine (L.le_opNorm _).trans ?_
  rw [← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left hdist (norm_nonneg L)).trans_eq (by dsimp [L]; ring)


end SingleControl.Phases
