module

public import Planar.FreeControl.Smoothing

/-! # Free evolution in a bounded domain, Lemma A.1 -/

@[expose] public noncomputable section
namespace Planar.FreeControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Interior.Multiple
variable {dom : Domain Ω Γ} {ν T Δ s b t d : ℝ} {F G : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
local notation "μΩ" => volume.restrict Ω

/-- The lift of a weak solution to the strong phase on every
positive-time subinterval, with (3.4) in the weak flux formulation.
Time is measured from the initial instant. -/
def RegularAfter (a : EnergyVelocity Ω ν T x F) : Prop :=
  (∃ v : ℝ → X Ω, ContinuousOn v (Ioc 0 T) ∧
    ∀ t ∈ Ioc 0 T, val Ω (v t) = a.U t) ∧
  ∀ d ∈ Ioo (0:ℝ) T, ∃ b : EnergyVelocity Ω ν (T-d) (a.U d) (fun r => F (d+r)),
    b.U = (fun r => a.U (d+r)) ∧ b.w = (fun r => a.w (d+r)) ∧ Nonempty (CurlPath b)

theorem regular_after (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (a : EnergyVelocity Ω ν T x F) : RegularAfter a := by
  have h := dom.strong_evolution hν
  refine ⟨⟨_,a.strong_continuous dom h hf,a.strong_value dom h hf⟩,?_⟩
  intro d hd
  exact a.after dom h hf (Ioo_subset_Ico_self hd) _ (a.strong_value dom h hf _ (Ioo_subset_Ioc_self hd))

/-- A single continuous map with values in the entire C([s,T],V)
path space, valid up to both endpoints of the interval. -/
theorem continuous_paths (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hs : 0 ≤ s) (hst : s < T) :
    ∃ P : C(X Ω,C(Icc s T,X Ω)), ∀ v : X Ω,
      (P v ⟨s,left_mem_Icc.mpr hst.le⟩ = v) ∧
      ∀ a : EnergyVelocity Ω ν (T-s) (val Ω v) (fun r => F (s+r)),
        Nonempty (CurlPath a) ∧ ∀ t : Icc s T, val Ω (P v t) = a.U (t.val-s) := by
  obtain ⟨S,hS⟩ := exists_flow dom hν hf
  let P : C(X Ω × Icc s T,X Ω) :=
    ⟨fun p => S p.2.val s p.1,(hS.joint dom hν hf).comp_continuous
      (f := fun p : X Ω × Icc s T => (s,p.2.val,p.1))
      (continuous_const.prodMk ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst))
      (fun p => ⟨hs,p.2.property⟩)⟩
  refine ⟨P.curry,?_⟩
  intro v
  have he : S s s v = v := (Link.zero.mp (hS s s hs le_rfl hst.le v)).symm
  refine ⟨he,?_⟩
  intro a
  refine ⟨dom.strong_evolution hν _ (sub_pos.mpr hst) v _ (shift hf hs le_rfl) a,?_⟩
  rintro ⟨t,ht⟩
  change val Ω (S t s v) = a.U (t-s)
  rcases ht.1.eq_or_lt with h|h
  · subst t
    rw [he,sub_self,a.initial]
  obtain ⟨b,hb⟩ := (Link.positive h).mp (hS s t hs ht.1 ht.2 v)
  obtain ⟨a',ha,_⟩ := a.restrict_time (sub_le_sub_right ht.2 s)
  have hu := (b.unique a' dom hν (shift hf hs ht.2)).1
    (right_mem_Icc.mpr (sub_nonneg.mpr ht.1))
  rw [ha] at hu
  exact hb.trans hu

/-- The joint and compact-diagonal assertions of A.1(iii) and 3.2(ii)
in the bounded domain. The nonautonomous propagator is characterized
by the velocity equation with the original shifted force. -/
theorem lemma_A_1_iii (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 ≤ T) (hf : MemLp F 2 τ) :
    ∃ S : ℝ → ℝ → X Ω → X Ω, Evolves ν T F S ∧
      ContinuousOn (fun p : ℝ × ℝ × X Ω => S p.2.1 p.1 p.2.2)
        {p | 0 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ T} ∧
      ∀ B : Set (X Ω), IsCompact B → ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → t-s < δ →
          ∀ v ∈ B, dist (S t s v) v < ε := by
  obtain ⟨S,hS⟩ := exists_flow dom hν hf
  refine ⟨S,hS,hS.joint dom hν hf,?_⟩
  intro B hB ε hε
  obtain ⟨δ,hδ,h⟩ := compact_idle dom hν hT hf hB hε
  exact ⟨δ,hδ,fun s t hs hst ht hd v hv =>
    h s t hs hst ht hd v hv _ (hS s t hs hst ht v)⟩

/-- Lemma A.1(i). The energy solution uses the local time r=t−s.
The strong path map uses physical time t. The uniqueness conclusion
identifies all velocity representatives, pointwise in H and a.e. in V. -/
theorem lemma_A_1_i (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hs : 0 ≤ s) (hst : s < T) :
    (∀ x : Solenoidal Ω, ∃ a : EnergyVelocity Ω ν (T-s) x.val (fun r => F (s+r)),
      RegularAfter a ∧ ∀ b : EnergyVelocity Ω ν (T-s) x.val (fun r => F (s+r)),
        EqOn a.U b.U (Icc 0 (T-s)) ∧ a.w =ᵐ[volume.restrict (Icc 0 (T-s))] b.w) ∧
    (∀ t ∈ Ioc s T, ∃ A : C(Solenoidal Ω,X Ω), ∀ x : Solenoidal Ω,
      ∀ a : EnergyVelocity Ω ν (T-s) x.val (fun r => F (s+r)),
        val Ω (A x) = a.U (t-s)) ∧
    (∃ P : C(X Ω,C(Icc s T,X Ω)), ∀ v : X Ω,
      (P v ⟨s,left_mem_Icc.mpr hst.le⟩ = v) ∧
      ∀ a : EnergyVelocity Ω ν (T-s) (val Ω v) (fun r => F (s+r)),
        Nonempty (CurlPath a) ∧ ∀ t : Icc s T, val Ω (P v t) = a.U (t.val-s)) := by
  have hf' := shift hf hs (le_refl T)
  refine ⟨?_,?_,continuous_paths dom hν hf hs hst⟩
  · intro x
    obtain ⟨a⟩ := dom.exists_energy_velocity (sub_pos.mpr hst) hν x.val x.property _ hf'
    exact ⟨a,regular_after dom hν hf' a,fun b => a.unique b dom hν hf'⟩
  intro t ht
  obtain ⟨A,hA⟩ := lemma_3_2_i dom hν hf hs ht.1 ht.2
  refine ⟨A,?_⟩
  intro x a
  obtain ⟨b,hb,_⟩ := a.restrict_time (sub_le_sub_right ht.2 s)
  exact ((hA x).2 b).trans (congrFun hb _)

end Planar.FreeControl
