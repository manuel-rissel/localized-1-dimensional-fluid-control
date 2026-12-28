module

public import Planar.WallData.Harmonic

/-! # Velocity reconstruction with arbitrary normal trace -/

@[expose] public noncomputable section
namespace Planar.WallData
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Planar.FreeControl
open scoped ENNReal
variable {dom : Domain Ω Γ} {ν T t : ℝ} {F : ℝ → H Ω}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {Q : Type*} [TopologicalSpace Q] {P : Type*} [TopologicalSpace P]

variable {ψ : Plane → ℝ}
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

open Planar.ArcControl
variable {x : Plane} {f g q : Plane → ℝ}

theorem prescribed_curl_unique {u v : H1 Ω} (hu : Prescribed dom q u)
    (hv : Prescribed dom q v) (he : curlJet Ω u.val = curlJet Ω v.val) :
    u = v := by
  let w : X Ω := ⟨(u-v).val,(u-v).property,hu.difference hv⟩
  have hz : curl Ω w = 0 := by
    change curlJet Ω (u.val-v.val) = _
    rw [map_sub,he,sub_self]
  have hw : w = 0 := dom.curl_bijective.1 (hz.trans (map_zero _).symm)
  exact sub_eq_zero.mp (Subtype.ext (congrArg (fun a : X Ω => a.val) hw))

theorem IsPotential.unique {u v : H1 Ω} (hu : IsPotential dom q u)
    (hv : IsPotential dom q v) : u = v :=
  prescribed_curl_unique hu.prescribed hv.prescribed (hu.irrotational.trans hv.irrotational.symm)

theorem IsPotential.reconstruction {u : H1 Ω} (hu : IsPotential dom q u) (w : Scalar Ω) :
    Prescribed dom q (u + dom.tangent w) ∧ IsCurl (u + dom.tangent w) w ∧
    ∀ v : H1 Ω, Prescribed dom q v → IsCurl v w → v = u + dom.tangent w := by
  refine ⟨prescribed_add hu.prescribed w,(isCurl_iff _ _).mpr ?_,?_⟩
  · rw [Submodule.coe_add,map_add,hu.irrotational,curl_tangent,zero_add]
  · intro v hv hw
    have he := reconstruct hv hu.prescribed hu.irrotational
    rwa [(isCurl_iff _ _).mp hw] at he

theorem IsPotential.recover {u v : H1 Ω} {w : Scalar Ω} (hu : IsPotential dom q u)
    (hv : Prescribed dom q v) (hw : IsCurl v w) :
    v = u + dom.tangent w :=
  (hu.reconstruction w).2.2 v hv hw

/-- Lemma 3.1 in the tangent phase space. The topology on the image
of the compactly supported smooth vorticities is the full H¹ topology. -/
theorem lemma_3_1_tangent (dom : Domain Ω Γ) :
    ∃ K : Scalar Ω ≃L[ℝ] X Ω, (∀ w, curl Ω (K w) = w) ∧
      (∀ v, K (curl Ω v) = v) ∧ DenseRange (K.toContinuousLinearMap.comp (TestSpace Ω).subtypeL) ∧
      ∀ w, tangentJet (K w) = dom.tangent w :=
  ⟨reconstruction dom.curl_bijective,curl_reconstruction _,reconstruction_curl _,
    dense_reconstruction _ (TestSpace Ω) (testSpace_dense dom.isOpen),fun _ => rfl⟩

/-- Lemma 3.1 for an arbitrary normal datum given by a wall primitive. -/
theorem lemma_3_1_primitive (dom : Domain Ω Γ) (h : ContDiff ℝ ∞ ψ)
    (he : EqOn (normal dom ψ) q (frontier Ω)) :
    (∃! U, IsPotential dom q U) ∧
    ∀ U, IsPotential dom q U → ∀ w, ∃! u, Prescribed dom q u ∧ IsCurl u w := by
  have hv := isPotential dom h he
  refine ⟨⟨_,hv,fun _ hk => hk.unique hv⟩,fun U hU w => ?_⟩
  obtain ⟨hp,hc,hu⟩ := hU.reconstruction w
  exact ⟨_,⟨hp,hc⟩,fun v e => hu v e.1 e.2⟩

end Planar.WallData
