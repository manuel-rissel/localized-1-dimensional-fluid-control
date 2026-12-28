module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.WallQuadraticSpace
public import Planar.Linearised.WallHodge

/-! # The Leray projection in each completed wall Sobolev space

In positive order we lift the actual projection using (4.2). The curl
costs one derivative and the inverse curl gains it back. For order zero
we use the orthogonal projection itself. The resulting operators agree
under the physical realization, including on the completions.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Quadratic

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open FlowAnalysis.GlobalVectorCalculus (planarCurl planarCurl_contDiff divergence_contDiff)
open scoped ContDiff

variable {Ω Γ : Set Plane} (dom : Domain Ω Γ)
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 600000

def rotation (m : ℕ) : Pair dom (m+1) →L[ℝ] State dom m :=
  (partialD dom m (1,0)).comp (ContinuousLinearMap.snd ℝ _ _) -
    (partialD dom m (0,1)).comp (ContinuousLinearMap.fst ℝ _ _)

theorem rotation_smooth (m : ℕ) {u : Plane → Plane} (hu : ContDiff ℝ ∞ u) :
    rotation dom m (jets dom (m+1) hu) =
      ofSmooth dom m ⟨planarCurl u,planarCurl_contDiff hu⟩ := by
  let a : Smooth := ⟨fun x => (u x).1,hu.fst⟩
  let b : Smooth := ⟨fun x => (u x).2,hu.snd⟩
  change partialD dom m (1,0) (ofSmooth dom (m+1) b) -
    partialD dom m (0,1) (ofSmooth dom (m+1) a) = _
  rw [partialD_smooth,partialD_smooth,← map_sub]
  rfl

def inverseCurl (m : ℕ) : State dom m →L[ℝ] Pair dom (m+1) :=
  (biot_gain dom m 0).choose.prod (biot_gain dom m 1).choose

theorem realize_inverseCurl (m : ℕ) (w : State dom m) :
    realize dom (m+1) (inverseCurl dom m w) = curlVelocity dom (scalar dom m w) :=
  realize_eq dom (m+1) _ _ ((biot_gain dom m 0).choose_spec w)
    ((biot_gain dom m 1).choose_spec w)

theorem project_eq_inverseCurl (m : ℕ) (p : Pair dom (m+1)) :
    project Ω (realize dom (m+1) p) = curlVelocity dom (scalar dom m (rotation dom m p)) := by
  refine (jets_dense dom (m+1)).induction_on p ?_ ?_
  · exact isClosed_eq ((project Ω).continuous.comp (realize dom (m+1)).continuous)
      ((curlVelocity dom).continuous.comp
        ((scalar dom m).continuous.comp (rotation dom m).continuous))
  · rintro ⟨u,hu⟩
    rw [rotation_smooth]
    exact project_smooth dom u hu _ (jets_ae dom (m+1) hu) _
      (scalar_ae dom m ⟨planarCurl u,planarCurl_contDiff hu⟩)

def leray : (m : ℕ) → Pair dom m →L[ℝ] Pair dom m
  | 0 => (atZero dom).comp ((project Ω).comp (realize dom 0))
  | m+1 => (inverseCurl dom m).comp (rotation dom m)

theorem realize_leray (m : ℕ) (p : Pair dom m) :
    realize dom m (leray dom m p) = project Ω (realize dom m p) := by
  cases m with
  | zero => exact realize_atZero dom _
  | succ m => exact (realize_inverseCurl dom m _).trans (project_eq_inverseCurl dom m p).symm

theorem leray_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Pair dom m, ‖leray dom m p‖ ≤ C * ‖p‖ := by
  refine ⟨‖leray dom m‖ + 1,by positivity,fun p => ((leray dom m).le_opNorm p).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

theorem leray_idempotent (m : ℕ) (p : Pair dom m) :
    leray dom m (leray dom m p) = leray dom m p := by
  apply realize_injective dom m
  rw [realize_leray,realize_leray]
  exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
    ((Solenoidal Ω).orthogonalProjectionOnto (realize dom m p)))

theorem rotation_leray (m : ℕ) (p : Pair dom (m+1)) :
    rotation dom m (leray dom (m+1) p) = rotation dom m p := by
  apply scalar_injective dom m
  apply (reconstruction dom.curl_bijective).injective
  apply val_injective dom.isOpen
  change curlVelocity dom _ = curlVelocity dom _
  rw [← project_eq_inverseCurl, ← project_eq_inverseCurl, ← realize_leray,
    leray_idempotent,realize_leray]

theorem realize_jets (m : ℕ) {u : Plane → Plane} (hu : ContDiff ℝ ∞ u) :
    realize dom m (jets dom m hu) = realize dom 0 (jets dom 0 hu) :=
  Lp.ext (Filter.EventuallyEq.trans (jets_ae dom m hu)
    (Filter.EventuallyEq.symm (jets_ae dom 0 hu)))

/-- A single smooth representative works for all orders. The physical
curl identity and the divergence constraint extend to the boundary. -/
theorem smooth_leray {u : Plane → Plane} (hu : ContDiff ℝ ∞ u) :
    ∃ (v : Plane → Plane) (hv : ContDiff ℝ ∞ v),
      (∀ m, leray dom m (jets dom m hu) = jets dom m hv) ∧
      (∀ x ∈ closure Ω, FlowAnalysis.PhysicalStress.divergence v x = 0) ∧
      EqOn (planarCurl v) (planarCurl u) (closure Ω) := by
  let w := scalar dom 0 (ofSmooth dom 0 ⟨planarCurl u,planarCurl_contDiff hu⟩)
  have hw : ⇑w =ᵐ[μΩ] planarCurl u := scalar_ae dom 0 _
  obtain ⟨U,hU,he⟩ := dom.smooth_reconstruction (planarCurl_contDiff hu) hw
  let v := fun x => (U x 0,U x 1)
  have hv : ContDiff ℝ ∞ v := vectorEquiv.symm.contDiff.comp hU
  have hep : ∀ᵐ x ∂μΩ, curlVelocity dom w x = WithLp.toLp 2 ![(v x).1,(v x).2] := by
    filter_upwards [he] with x hx
    refine hx.trans ?_
    ext i
    fin_cases i <;> rfl
  obtain ⟨hd,hc⟩ := hodge dom w _ (planarCurl_contDiff hu).continuous hw v hv hep
  refine ⟨v,hv,fun m => ?_,?_,hc.closure (planarCurl_contDiff hv).continuous
    (planarCurl_contDiff hu).continuous⟩
  · apply realize_injective dom m
    rw [realize_leray,project_smooth dom u hu _ (jets_ae dom m hu) w hw]
    exact Lp.ext (Filter.EventuallyEq.trans hep (Filter.EventuallyEq.symm (jets_ae dom m hv)))
  · have hd' : EqOn (FlowAnalysis.PhysicalStress.divergence v) (fun _ => 0) Ω :=
      fun x hx => hd x hx
    exact fun _ hx => hd'.closure (divergence_contDiff hv).continuous continuous_const hx

end Planar.Linearised.Wall.Quadratic
