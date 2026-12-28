module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.Motion
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Nonidentity periods of proper subgroups of the integer lattice -/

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

open PhysicalTranslation (translate)

theorem integer_period (H : AddSubgroup ℤ) (h : (1:ℤ) ∉ H) :
    ∃ r : ℝ, (∀ a ∈ H, ∃ n : ℤ, (a:ℝ) * r = n) ∧ ∀ n : ℤ, r ≠ n := by
  obtain ⟨d,rfl⟩ := H.isAddCyclic_iff_exists_zmultiples_eq_top.mp inferInstance
  by_cases hd : d = 0
  · subst d
    refine ⟨1/2,?_,?_⟩
    · intro a ha
      obtain ⟨b,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
      exact ⟨0,by simp⟩
    · intro n hn
      have e : (2:ℤ)*n = 1 := by exact_mod_cast (show 2*(n:ℝ) = 1 by linarith)
      omega
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  refine ⟨(d:ℝ)⁻¹,?_,?_⟩
  · intro a ha
    obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
    exact ⟨n,by simp [hd']⟩
  · intro n hn
    apply h
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨n,?_⟩
    rw [zsmul_eq_mul]
    have h1 : (n:ℝ)*d = 1 := by rw [← hn,inv_mul_cancel₀ hd']
    exact_mod_cast h1

def IsPeriod (Z : Set Freq) (p : Plane) : Prop := ∀ k ∈ Z, ∃ n : ℤ, phase k p = n

/-- A nonidentity translation fixed by the entire subgroup. Project onto
the first axis, then look at the vertical kernel if the projection is onto. -/
theorem proper_period {Z : Set Freq} (h : AddSubgroup.closure Z ≠ ⊤) :
    ∃ p : Plane, IsPeriod Z p ∧ ∃ k : Freq, k ≠ 0 ∧ ∀ n : ℤ, phase k p ≠ n := by
  let H := AddSubgroup.closure Z
  by_cases h₁ : (1:ℤ) ∈ H.map (AddMonoidHom.fst ℤ ℤ)
  · obtain ⟨⟨x,b⟩,hb,hx⟩ := h₁
    change x = 1 at hx
    subst x
    have h₂ : (1:ℤ) ∉ H.comap (AddMonoidHom.inr ℤ ℤ) := by
      intro he
      change ((0,1):Freq) ∈ H at he
      apply h
      apply top_unique
      rintro ⟨u,v⟩ _
      have em : (u,v) = u • ((1,b):Freq) + (v-u*b) • ((0,1):Freq) := by
        ext <;> simp
      rw [em]
      exact H.add_mem (H.zsmul_mem hb _) (H.zsmul_mem he _)
    obtain ⟨r,hr,hn⟩ := integer_period _ h₂
    refine ⟨(-(b:ℝ)*r,r),?_,(0,1),by simp,by simpa [phase_apply] using hn⟩
    intro k hk
    have hm : (k.2-k.1*b) ∈ H.comap (AddMonoidHom.inr ℤ ℤ) := by
      have he : ((0,k.2-k.1*b):Freq) = k - k.1 • ((1,b):Freq) := by
        ext <;> simp
      change ((0,k.2-k.1*b):Freq) ∈ H
      rw [he]
      exact H.sub_mem (AddSubgroup.subset_closure hk) (H.zsmul_mem hb _)
    obtain ⟨n,he⟩ := hr _ hm
    refine ⟨n,?_⟩
    rw [phase_apply,← he]
    push_cast
    ring
  obtain ⟨r,hr,hn⟩ := integer_period _ h₁
  refine ⟨(r,0),?_,(1,0),by simp,by simpa [phase_apply] using hn⟩
  intro k hk
  obtain ⟨n,he⟩ := hr k.1 ⟨k,AddSubgroup.subset_closure hk,rfl⟩
  exact ⟨n,by simpa [phase_apply] using he⟩

theorem shift_mode {p : Plane} {k : Freq} (h : ∃ n : ℤ, phase k p = n) (b : Bool) :
    translate p (mode k b) = mode k b := by
  obtain ⟨n,hn⟩ := h
  have hp : angle k p = n * (2 * Real.pi) := by rw [angle_apply,hn,mul_comm,period]
  apply Subtype.ext
  funext x
  rw [PhysicalTranslation.translate_apply]
  cases b
  · change (cosine k _).val (x-p) = (cosine k _).val x
    rw [cosine_apply,cosine_apply,map_sub,hp,Real.cos_sub_int_mul_two_pi]
  · change (sine k _).val (x-p) = (sine k _).val x
    rw [sine_apply,sine_apply,map_sub,hp,Real.sin_sub_int_mul_two_pi]

theorem shift_moves {p : Plane} {k : Freq} (hk : k ≠ 0) (h : ∀ n : ℤ, phase k p ≠ n) :
    translate p (phases.cosine k) ≠ phases.cosine k := by
  have hn : tangent k ≠ 0 := by
    intro e
    apply hk
    have h₁ := congrArg Prod.snd e
    have h₂ := congrArg Prod.fst e
    apply Prod.ext <;> simp_all [tangent,coords,turn]
  intro he
  have hp := congrArg (fun v : SmoothField => v.val p) he
  change (cosine k (tangent k)).val (p-p) = (cosine k (tangent k)).val p at hp
  rw [sub_self,cosine_apply,cosine_apply,map_zero,Real.cos_zero,one_smul] at hp
  have hc : Real.cos (angle k p) = 1 :=
    smul_left_injective ℝ hn (hp.symm.trans (one_smul _ _).symm)
  obtain ⟨n,he⟩ := (Real.cos_eq_one_iff _).mp hc
  apply h n
  rw [angle_apply,mul_comm,← period] at he
  exact mul_left_cancel₀ period_pos.ne' he.symm

end Planar.FourierControl
