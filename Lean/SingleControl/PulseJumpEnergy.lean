module

public import SingleControl.PulseSegment
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# The kinetic work identity with finitely many jump times

Splitting at the last jump only needs one-sided values from the tested
equations. The formula includes the kinetic cross term at each jump.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 1050000

variable {Ω Γ : Set Plane} {T a b : ℝ} {u : ℝ → X Ω}
  {D : ℝ → X Ω →L[ℝ] ℝ} {x y : H Ω}

theorem gap_power (dom : Domain Ω Γ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hu : MemLp u 2 (time T)) (hd : MemLp D 2 (time T))
    (hx : x ∈ Solenoidal Ω) (hy : y ∈ Solenoidal Ω)
    (J : X Ω → ℝ)
    (hx' : ∀ z, ⟪val Ω z,x⟫_ℝ = (∫ r in (0:ℝ)..a, D r z) + J z)
    (hm : ∀ z : X Ω, ∀ᵐ t ∂volume.restrict (Ioo a b), ⟪val Ω z,val Ω (u t)⟫_ℝ =
      (∫ r in (0:ℝ)..t, D r z) + J z)
    (hy' : ∀ z, ⟪val Ω z,y⟫_ℝ = (∫ r in (0:ℝ)..b, D r z) + J z) :
    ‖y‖^2 = ‖x‖^2 + 2 * ∫ r in a..b, D r (u r) := by
  have h (z : X Ω) (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ r in (0:ℝ)..t, D r z) + J z = ⟪val Ω z,x⟫_ℝ + ∫ r in a..t, D r z := by
    have hi : IntegrableOn (fun r => D r z) (Icc 0 T) :=
      (eval_memLp z hd).integrable (by norm_num)
    have hi₀ := (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
      (hi.mono_set (Icc_subset_Icc_right (hab.trans hb)))
    have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hi.mono_set (Icc_subset_Icc ha (ht.2.trans hb)))
    rw [hx',← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁]
    abel
  refine segment_power dom ha hab hb hu hd hx hy ?_ (fun z => (hy' z).trans
    (h _ _ (right_mem_Icc.mpr hab)))
  intro z
  filter_upwards [hm z,ae_restrict_mem measurableSet_Ioo] with t h₁ ht
  exact h₁.trans (h _ _ (Ioo_subset_Icc_self ht))

variable {ι : Type*} [Fintype ι] {τ : ι → ℝ} {d : ι → H Ω} {U : ℝ → H Ω}

def arrived (τ : ι → ℝ) (t : ℝ) := Finset.univ.filter (fun i => τ i ≤ t)

theorem mem_arrived {i : ι} {t : ℝ} : i ∈ arrived τ t ↔ τ i ≤ t := by simp [arrived]

def jumpWork (τ : ι → ℝ) (d : ι → H Ω) (U : ℝ → H Ω) (i : ι) :=
  ‖U (τ i)‖^2 - ‖U (τ i) - d i‖^2

structure JumpLaw (T : ℝ) (u : ℝ → X Ω) (D : ℝ → X Ω →L[ℝ] ℝ)
    (U : ℝ → H Ω) (τ : ι → ℝ) (d : ι → H Ω) : Prop where
  graph : MemLp u 2 (time T)
  load : MemLp D 2 (time T)
  positive : ∀ i, 0 < τ i
  separate : Function.Injective τ
  tangent : ∀ t ∈ Icc 0 T, U t ∈ Solenoidal Ω
  jumps : ∀ i, d i ∈ Solenoidal Ω
  agrees : U =ᵐ[time T] fun t => val Ω (u t)
  law : ∀ t ∈ Icc 0 T, ∀ z, ⟪val Ω z,U t⟫_ℝ = (∫ r in (0:ℝ)..t, D r z) +
    (⟪val Ω z,U 0⟫_ℝ + ∑ i ∈ arrived τ t, ⟪val Ω z,d i⟫_ℝ)

namespace JumpLaw

private def start (U : ℝ → H Ω) (d : ι → H Ω) (D : ℝ → X Ω →L[ℝ] ℝ) (S : Finset ι)
    (t : ℝ) (z : X Ω) :=
  (∫ r in (0:ℝ)..t, D r z) + (⟪val Ω z,U 0⟫_ℝ + ∑ i ∈ S, ⟪val Ω z,d i⟫_ℝ)

private theorem gap (a' : JumpLaw T u D U τ d) (dom : Domain Ω Γ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hy : y ∈ Solenoidal Ω) (S : Finset ι)
    (hs : ∀ t ∈ Ico a b, arrived τ t = S)
    (he : ∀ z, ⟪val Ω z,y⟫_ℝ = start U d D S b z)
    (he' : ∀ z, ⟪val Ω z,U a⟫_ℝ = start U d D S a z) :
    ‖y‖^2 = ‖U a‖^2 + 2 * ∫ r in a..b, D r (u r) := by
  refine gap_power dom ha hab hb a'.graph a'.load (a'.tangent a ⟨ha,hab.trans hb⟩) hy
    (fun z => (⟪val Ω z,U 0⟫_ℝ + ∑ i ∈ S, ⟪val Ω z,d i⟫_ℝ)) he' ?_ he
  intro z
  have hsub : Ioo a b ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc ha hb)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub a'.agrees,
    ae_restrict_mem measurableSet_Ioo] with t ht ht'
  rw [← ht,a'.law t (hsub ht'),hs t ⟨ht'.1.le,ht'.2⟩]

private theorem remove [DecidableEq ι] (a' : JumpLaw T u D U τ d) (i : ι) (hi : τ i ≤ T) :
    ∀ z, ⟪val Ω z,U (τ i) - d i⟫_ℝ = start U d D ((arrived τ (τ i)).erase i) (τ i) z := by
  classical
  intro z
  rw [inner_sub_right,a'.law (τ i) ⟨(a'.positive i).le,hi⟩ z,start,
    ← Finset.add_sum_erase _ _ (mem_arrived.mpr (le_refl (τ i)))]
  abel

theorem power (a' : JumpLaw T u D U τ d) (dom : Domain Ω Γ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖U t‖^2 = ‖U 0‖^2 + 2 * (∫ r in (0:ℝ)..t, D r (u r)) +
      ∑ i ∈ arrived τ t, jumpWork τ d U i := by
  classical
  suffices ∀ (S : Finset ι) (b : ℝ) (y : H Ω), b ∈ Icc 0 T → y ∈ Solenoidal Ω →
      (∀ i ∈ S, τ i ≤ b) → (∀ i, τ i < b → i ∈ S) →
      (∀ z, ⟪val Ω z,y⟫_ℝ = start U d D S b z) →
      ‖y‖^2 = ‖U 0‖^2 + 2 * (∫ r in (0:ℝ)..b, D r (u r)) +
        ∑ i ∈ S, jumpWork τ d U i by
    exact this _ _ _ ht (a'.tangent t ht) (fun i hi => mem_arrived.mp hi)
      (fun i hi => mem_arrived.mpr hi.le) (a'.law t ht)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro b y hb hy hle hlt he
    by_cases h : S.Nonempty
    · obtain ⟨i,hi,hmax⟩ := S.exists_max_image τ h
      have hi₀ := (a'.positive i).le
      have hi₁ := hle i hi
      have hi₂ := hi₁.trans hb.2
      have hs (t : ℝ) (ht : τ i ≤ t) (h : t < b ∨ t = τ i) : arrived τ t = S := by
        ext j
        rw [mem_arrived]
        refine ⟨fun hj => ?_,fun hj => (hmax j hj).trans ht⟩
        rcases h with h|rfl
        · exact hlt j (hj.trans_lt h)
        rcases hj.eq_or_lt with hj|hj
        · simpa only [a'.separate hj] using hi
        exact hlt j (hj.trans_le hi₁)
      have hs' := hs (τ i) le_rfl (Or.inr rfl)
      have hi' : ∀ z, ⟪val Ω z,U (τ i)⟫_ℝ = start U d D S (τ i) z := by
        rw [← hs']
        exact a'.law _ ⟨hi₀,hi₂⟩
      have hg := a'.gap dom hi₀ hi₁ hb.2 hy S (fun t ht => hs _ ht.1 (Or.inl ht.2)) he hi'
      have hr := a'.remove i hi₂
      rw [hs'] at hr
      have hp := ih _ (Finset.erase_ssubset hi) (τ i) (U (τ i) - d i) ⟨hi₀,hi₂⟩
        ((Solenoidal Ω).sub_mem (a'.tangent _ ⟨hi₀,hi₂⟩) (a'.jumps i))
        (fun j hj => hmax j (Finset.mem_erase.mp hj).2)
        (fun j hj => Finset.mem_erase.mpr ⟨fun h => hj.ne (congrArg τ h),
          hlt j (hj.trans_le hi₁)⟩) hr
      have hp' : IntegrableOn (fun s => D s (u s)) (Icc 0 T) := power_integrable a'.load a'.graph
      have h₀ := (intervalIntegrable_iff_integrableOn_Icc_of_le hi₀).mpr
        (hp'.mono_set (Icc_subset_Icc_right hi₂))
      have h₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hi₁).mpr
        (hp'.mono_set (Icc_subset_Icc hi₀ hb.2))
      rw [← intervalIntegral.integral_add_adjacent_intervals h₀ h₁,
        ← Finset.add_sum_erase _ _ hi,jumpWork]
      linarith only [hg,hp]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h] at hlt he ⊢
      rw [Finset.sum_empty,add_zero]
      refine a'.gap dom le_rfl hb.1 hb.2 hy ∅ ?_ he ?_
      · intro t ht
        ext i
        rw [mem_arrived]
        exact ⟨fun hi => hlt i (hi.trans_lt ht.2),fun hi => (Finset.notMem_empty i hi).elim⟩
      · intro z
        simp [start]

end JumpLaw

end SingleControl.Pulse.Cartesian
