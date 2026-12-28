module
public import SingleControl.AppendixWallFamilies

/-! # Continuous background loads and a common force budget -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

open Planar.WallData (read read_ae joint_read)
variable {Ω E Γ : Set Plane} {T b : ℝ} {S : Type} [TopologicalSpace S]
  {a : S → ℝ → ℝ} {g : S → ℝ → Plane → ℝ}

variable {F : S → Lp (H Ω) 2 (time T)} {h : Background Ω b T a g}

theorem force_sample (h : Background Ω b T a g) (dom : Domain Ω Γ) (hf : Continuous F) :
    ∃ G : S → Lp (H Ω) 2 (time T), Continuous G ∧
    ∀ k, ⇑(G k) =ᵐ[time T] background (h.z dom k) (F k) := by
  let D := fun k t => (h.z dom k).grad t + (h.z dom k).dt t
  refine (time_sample (g := D) T ((h.slope dom).add (h.derivative dom))).elim ?_
  intro L he
  refine ⟨fun k => (turnField Ω).compLpL 2 (time T) (F k) - L k,
    (((turnField Ω).compLpL 2 (time T)).continuous.comp hf).sub he.1,fun k => ?_⟩
  filter_upwards [(turnField Ω).coeFn_compLpL (F k),he.2 k,
    Lp.coeFn_sub ((turnField Ω).compLpL 2 (time T) (F k)) (L k)] with t ht hL hr
  simp only [hr,Pi.sub_apply,ht,hL,background,D,sub_add_eq_sub_sub]

theorem force_bound [CompactSpace S] (h : Background Ω b T a g) (dom : Domain Ω Γ)
    (hf : Continuous F) (C : ℝ) :
    ∃ X₀ : ℝ, C ≤ X₀ ∧ ∀ k, (∫ t in Icc 0 T, ‖background (h.z dom k) (F k) t‖^2) ≤ X₀ := by
  obtain ⟨G,hG,he⟩ := force_sample h dom hf
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  refine ⟨max C (R^2),le_max_left _ _,fun k => le_trans ?_ (le_max_right _ _)⟩
  have hr := pow_le_pow_left₀ (norm_nonneg _) (hR k (mem_univ _)) 2
  rw [Lp.norm_sq_eq_integral_norm_sq] at hr
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hr
  filter_upwards [he k] with t ht
  rw [ht]

theorem body_load {h : Background (interior E) b T a g}
    (dom : Domain (interior E) Γ) {F : S → Lp (H (interior E)) 2 (time T)} (hf : Continuous F) :
    ∃ J : S → Load (interior E) T, Continuous J ∧
      ∀ k, BodyWall (F k) (wallPair (h.z dom k)) (J k) := by
  let D := fun k t => testPair (val (interior E)) (turnField (interior E) ((h.z dom k).grad t))
    + testPair (curl (interior E)) ((h.z dom k).g t)
  have hd : Continuous (fun z : S × ℝ => D z.1 z.2) :=
    ((testPair (val (interior E))).continuous.comp
      ((turnField (interior E)).continuous.comp (h.slope dom))).add
        ((testPair (curl (interior E))).continuous.comp (h.scalar dom))
  refine (time_sample (g := D) T hd).elim ?_
  intro G he
  refine ⟨_,((body (interior E) T).continuous.comp hf).add he.1,fun k => ?_⟩
  filter_upwards [body_eq (F k),he.2 k,Lp.coeFn_add (body (interior E) T (F k)) (G k)]
    with t h₁ h₂ h₃
  intro w
  change (body (interior E) T (F k) + G k : Load (interior E) T) t w = _
  rw [h₃,Pi.add_apply,h₁,h₂]
  rfl

end SingleControl.AppendixWall
