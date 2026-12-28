module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.Exclude

/-! # The least real dimension of a locally saturating Fourier family -/

@[expose] public noncomputable section
namespace Planar.FourierControl
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.Fourier
open RealSmoothSobolev (SmoothField realize smooth periodic)
open Planar.FourierInteraction
open ControlFoundations.Registry (period period_pos)
open FourierLeray (Frequency Coefficient)
open TorusFourier (fourier TorusL2)
open PhysicalPhaseSpace (solenoidalFields)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open Module

variable {k l : Freq} {Z : Set Freq}

theorem tangent_ne (hk : k ≠ 0) : tangent k ≠ 0 := by
  intro h
  have he := congrArg Prod.fst h
  have hf := congrArg Prod.snd h
  simp [tangent,coords,turn] at he hf
  exact hk (Prod.ext hf he)

theorem sine_ne (hk : k ≠ 0) : phases.sine k ≠ 0 := by
  let d := angle k (coords k)
  have hd : d ≠ 0 := by
    rw [show d = period * (ip k k : ℝ) by rw [← phase_coords]; rfl,
      show ip k k = lenSq k by simp [ip,lenSq,sq]]
    exact mul_ne_zero period_pos.ne' (by exact_mod_cast nonzero_square hk)
  let p := (Real.pi/2/d) • coords k
  have hp : angle k p = Real.pi/2 := by
    rw [show p = _ from rfl,map_smul]
    exact div_mul_cancel₀ _ hd
  intro h
  have he : (sine k (tangent k)).val p = 0 := congrArg (fun x : SmoothField => x.val p) h
  rw [sine_apply,hp,Real.sin_pi_div_two,one_smul] at he
  exact tangent_ne hk he

theorem independent (hk : k ≠ 0) : LinearIndependent ℝ (mode k) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h
  rw [Fintype.sum_bool] at h
  change g true • phases.sine k + g false • phases.cosine k = 0 at h
  have he : g true • (sine k (tangent k)).val 0 +
      g false • (cosine k (tangent k)).val 0 = 0 :=
    congrArg (fun x : SmoothField => x.val 0) h
  simp only [cosine_apply,sine_apply,map_zero,Real.sin_zero,Real.cos_zero,zero_smul,
    one_smul,smul_zero,zero_add] at he
  have hf := (smul_eq_zero.mp he).resolve_right (tangent_ne hk)
  rw [hf,zero_smul,add_zero] at h
  rintro (_|_)
  · exact hf
  · exact (smul_eq_zero.mp h).resolve_right (sine_ne hk)

theorem single_dim (hk : k ≠ 0) :
    finrank ℝ (Modes.hull phases {k}) = 2 := by
  have he : Modes.fields phases {k} = Set.range (mode k) := by
    ext x
    constructor
    · rintro ⟨v,hv,h⟩
      rw [Set.mem_singleton_iff.mp hv] at h
      rcases h with rfl|rfl
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
    · rintro ⟨b,rfl⟩
      refine ⟨k,rfl,?_⟩
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
  rw [Modes.hull,he,finrank_span_eq_card (independent hk)]
  simp

theorem shell_disjoint (hd : lenSq k ≠ lenSq l) :
    Disjoint (Modes.hull phases {k}) (Modes.hull phases {l}) := by
  apply Submodule.disjoint_def.mpr
  intro u hk hl
  by_contra hn
  have hne : realize 0 u ≠ 0 := (map_ne_zero_iff _ (RealSmoothSobolev.realize_injective 0)).mpr hn
  have he := smul_left_injective ℝ hne
    ((eigen_hull 0 (r := lenSq k) (by simp) hk).symm.trans
      (eigen_hull 0 (r := lenSq l) (by simp) hl))
  have he' := mul_left_cancel₀ (pow_ne_zero 2 period_pos.ne') he
  apply hd
  exact_mod_cast he'

theorem pair_dim (hk : k ≠ 0) (hl : l ≠ 0) (hd : lenSq k ≠ lenSq l) :
    finrank ℝ (Modes.hull phases {k} ⊔ Modes.hull phases {l} : Submodule ℝ SmoothField) = 4 := by
  let _ := finite_hull (Z := {k})
  let _ := finite_hull (Z := {l})
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Modes.hull phases {k}) (Modes.hull phases {l})
  rw [(shell_disjoint hd).eq_bot,single_dim hk,single_dim hl] at h
  simpa using h

theorem single_le (hk : k ∈ Z) : Modes.hull phases {k} ≤ Modes.hull phases Z := by
  apply Submodule.span_mono
  rintro u ⟨v,hv,hu⟩
  exact ⟨v,Set.mem_singleton_iff.mp hv ▸ hk,hu⟩

theorem least_dimension [Fintype Z] (hz : ∀ k ∈ Z, k ≠ 0)
    (hs : LocallySaturating (Modes.hull phases Z)) :
    4 ≤ finrank ℝ (Modes.hull phases Z) := by
  let _ := finite_hull (Z := Z)
  obtain ⟨k,hk,l,hl,hd⟩ := (lattice_of_local hz hs).2
  rw [← pair_dim (hz _ hk) (hz _ hl) hd]
  exact Submodule.finrank_mono (sup_le (single_le hk) (single_le hl))

def signedPair (k l : Freq) : Set Freq := {k,-k,l,-l}

theorem signed_hull (k l : Freq) :
    Modes.hull phases (signedPair k l) = Modes.hull phases {k} ⊔ Modes.hull phases {l} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    have he (z : Freq) (h : Modes.hull phases {z} ≤ Modes.hull phases {k} ⊔ Modes.hull phases {l}) :
        Modes.Active phases (Modes.hull phases {k} ⊔ Modes.hull phases {l}) z ∧
        Modes.Active phases (Modes.hull phases {k} ⊔ Modes.hull phases {l}) (-z) := by
      have hc : phases.cosine z ∈ Modes.hull phases {k} ⊔ Modes.hull phases {l} :=
        h (mode_mem (Set.mem_singleton z) false)
      have hs : phases.sine z ∈ Modes.hull phases {k} ⊔ Modes.hull phases {l} :=
        h (mode_mem (Set.mem_singleton z) true)
      rw [Modes.Active,Modes.Active,phases.cos_neg,phases.sin_neg]
      exact ⟨⟨hc,hs⟩,Submodule.neg_mem _ hc,hs⟩
    rintro u ⟨v,hv,hu⟩
    simp only [signedPair,Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    have ha : Modes.Active phases (Modes.hull phases {k} ⊔ Modes.hull phases {l}) v := by
      rcases hv with rfl|rfl|rfl|rfl
      · exact (he _ le_sup_left).1
      · exact (he _ le_sup_left).2
      · exact (he _ le_sup_right).1
      · exact (he _ le_sup_right).2
    rcases hu with rfl|rfl
    · exact ha.1
    · exact ha.2
  · apply sup_le <;> apply single_le <;> simp [signedPair]

theorem unsigned_hull (k l : Freq) :
    Modes.hull phases {k,l} = Modes.hull phases {k} ⊔ Modes.hull phases {l} := by
  apply le_antisymm
  · rw [← signed_hull]
    apply Submodule.span_mono
    rintro u ⟨v,hv,hu⟩
    exact ⟨v,by simp [signedPair] at *; tauto,hu⟩
  · apply sup_le <;> apply single_le <;> simp

theorem pair_test (hk : k ≠ 0) (hl : l ≠ 0) :
    LocallySaturating (Modes.hull phases (signedPair k l)) ↔
    (wedge k l = 1 ∨ wedge k l = -1) ∧ lenSq k ≠ lenSq l := by
  have hz : ∀ z ∈ ({k,l} : Set Freq), z ≠ 0 := by simp [hk,hl]
  rw [signed_hull,← unsigned_hull,← pair_criterion hk hl,lattice_criterion hz]
  exact ⟨lattice_of_local hz,local_of_lattice hz⟩

/-- The four-dimensional example following Corollary 6.4. -/
theorem optimal_example :
    LocallySaturating (Modes.hull phases (signedPair (1,0) (1,1))) ∧
    finrank ℝ (Modes.hull phases (signedPair (1,0) (1,1))) = 4 := by
  constructor
  · rw [pair_test (by simp) (by simp)]
    norm_num [wedge,lenSq]
  · rw [signed_hull]
    exact pair_dim (by simp) (by simp) (by norm_num [lenSq])

end Planar.FourierControl
