module
public import SingleControl.AppendixWallLoad

/-! # Construction of admissible inputs with a final free interval -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

variable {A Γ E : Set Plane} {T b N K L δ R x y : ℝ} {S : Type} [TopologicalSpace S]
  {a : S → ℝ → ℝ} {g : S → ℝ → Plane → ℝ} {s : Switched.Stream}
  {h : Background (interior A) b T a g} {dom : Domain (interior A) Γ}
  {F : S → Lp (H (interior A)) 2 (time T)} {w : S → Scalar (interior A)}
  {Y : H (interior A)} {v : H1 (interior A)} {I : S → Inputs (interior A) T}

theorem zero_product {Ω : Set Plane} (z : Scalar Ω) : Flux.term z 0 = 0 := by
  have hz : ∀ᵐ x ∂volume.restrict Ω, ‖(0 : H Ω) x‖ ≤ 0 := by
    filter_upwards [Lp.coeFn_zero Vec 2 (volume.restrict Ω)] with x hx
    rw [hx,Pi.zero_apply,norm_zero]
  exact norm_le_zero_iff.mp ((Flux.bounded z le_rfl hz).2.trans_eq (zero_mul _))

theorem zero_dual {Ω : Set Plane} (z : Scalar Ω) (Y U : H Ω) {r : ℝ} (hr : r = 0) :
    -⟪Flux.term z (r • Y),U⟫_ℝ = 0 := by
  rw [hr,zero_smul,zero_product,inner_zero_left,neg_zero]

theorem off (dom : Domain (interior A) Γ) (h : Background (interior A) b T a g)
    {J : Load (interior A) T} {B : JointWall.Drift (interior A) T} (k : S)
    (hJ : BodyWall (F k) (wallPair (h.z dom k)) J)
    (hB : DriftLoad (fun t => a k t • Y) B) (hb : 0 ≤ b) (u : V (interior A) T) :
    BodyOnly b (J + B u) (F k) := by
  have H₁ : ∀ᵐ t ∂time T, t ∈ Icc b T →
      (J+B u : Load (interior A) T) t = testPair (val (interior A)) (F k t) := by
    filter_upwards [hJ,hB u,Lp.coeFn_add J (B u)] with t hj hd he
    intro ht
    rw [he,Pi.add_apply]
    refine ContinuousLinearMap.ext fun z => ?_
    change J t z + B u t z = ⟪val (interior A) z,F k t⟫_ℝ
    have ht' : B u t z = 0 := (hd z).trans (zero_dual _ Y _ (h.free k t ht).1)
    exact (congrArg₂ (· + ·) (hj z) ht').trans (by
      rw [add_zero,h.wall_zero dom k t ht,add_zero])
  exact (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hb) H₁).mp
    ((ae_restrict_mem measurableSet_Icc).mono (fun _ ht h' => h' ht))

structure Ready (dom : Domain (interior A) Γ) (h : Background (interior A) b T a g)
    (w : S → Scalar (interior A)) (F : S → Lp (H (interior A)) 2 (time T))
    (Y : H (interior A)) (N : ℝ) (I : S → Inputs (interior A) T) : Prop where
  nonneg : 0 ≤ N
  lift : ∀ᵐ x ∂volume.restrict (interior A), ‖Y x‖ ≤ N
  velocity : ∀ k, Velocity T N (fun t => a k t • Y)
  family : Inputs.Family I
  admissible : ∀ k, (I k).Admissible b (N * ‖curl (interior A)‖)
  force : ∀ k, (I k).body = F k
  body : ∀ k, BodyWall (I k).body (wallPair (h.z dom k)) (I k).F
  load : ∀ k, DriftLoad (fun t => a k t • Y) (I k).B
  initial : ∀ k, recover dom (w k) = (I k).x

theorem prepare [CompactSpace S] (dom : Domain (interior A) Γ)
    (h : Background (interior A) b T a g) (hw : Continuous w) (hf : Continuous F)
    (hb : 0 < b) (hv : ⇑Y =ᵐ[volume.restrict (interior A)] fun x => vector (Extension.field s.ψ x)) :
    ∃ N I, Ready dom h w F Y N I := by
  obtain ⟨R,hR⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (vectorEquiv.continuous.comp (Extension.field_smooth s.smooth).continuous).continuousOn
  have hy : ∀ᵐ x ∂volume.restrict (interior A), ‖Y x‖ ≤ max R 0 := by
    filter_upwards [hv,ae_restrict_mem dom.isOpen.measurableSet] with x hx hi
    rw [hx]
    exact (hR x (subset_closure hi)).trans (le_max_left _ _)
  refine (drift dom (le_max_right _ _) hy h.amplitude T).elim ?_
  intro N hN
  refine hN.2.2.2.elim ?_
  intro B hB
  refine (body_load (h := h) dom hf).elim ?_
  intro J hJ
  let I := fun k => (⟨recover dom (w k),J k,B k,F k⟩ : Inputs (interior A) T)
  refine ⟨N,I,hN.1,hN.2.1,hN.2.2.1,⟨(recover dom).continuous.comp hw,hJ.1,hB.1,hf⟩,
    fun k => ⟨val_mem _ _,(hB.2 k).1,?_⟩,fun _ => rfl,hJ.2,fun k => (hB.2 k).2,fun _ => rfl⟩
  exact off dom h k (hJ.2 k) (hB.2 k).2 hb.le

end SingleControl.AppendixWall
