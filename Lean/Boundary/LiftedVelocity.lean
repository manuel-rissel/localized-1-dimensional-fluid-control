module

public import Boundary.Lift

/-!
# Velocity with prescribed normal trace

The harmonic lifts carry the two fluxes. The tangent summand carries all
the vorticity and depends continuously on it in the H¹ norm.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section

open Set
open scoped InnerProductSpace

namespace LocalizedBoundary.Spatial.Lifts

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} (l : Lifts c) (hc : Function.Bijective (curl Ω))

/-- Recover the full velocity from the flux amplitudes and vorticity. -/
def recover (a d : ℝ) (ω : Scalar Ω) : H1 Ω :=
  a • l.first + d • l.second + ⟨(reconstruction hc ω).val, (reconstruction hc ω).property.1⟩

theorem recover_normal (a d : ℝ) (ω : Scalar Ω) :
    NormalTrace c a d ((l.recover hc a d ω).val 0) := by
  intro q hq hk
  change (∫ x in Ω, ⟪gradient q x,
    (a • l.first.val 0 + d • l.second.val 0 + val Ω (reconstruction hc ω)) x⟫_ℝ) =
    fluxPair c a d q
  rw [← inner_ofTest Ω (gradient q) (continuous_gradient hq) (compact_gradient hk)]
  change ⟪gradTest Ω q hq hk, _⟫_ℝ = _
  rw [inner_add_right, (val_mem Ω (reconstruction hc ω)) q hq hk, add_zero,
    inner_add_right, inner_smul_right, inner_smul_right, l.normal_first.pair q hq hk,
    l.normal_second.pair q hq hk, fluxPair_split c hq.continuous a d]

theorem recover_curl (a d : ℝ) (ω : Scalar Ω) :
    IsCurl (l.recover hc a d ω) ω := by
  apply (isCurl_iff _ _).mpr
  change curlJet Ω (a • l.first.val + d • l.second.val + (reconstruction hc ω).val) = ω
  rw [map_add, map_add, map_smul, map_smul, l.curl_first, l.curl_second, smul_zero, smul_zero,
    zero_add, zero_add]
  exact curl_reconstruction hc ω

theorem continuous_recover :
    Continuous (fun p : ℝ × ℝ × Scalar Ω => l.recover hc p.1 p.2.1 p.2.2) := by
  unfold recover
  exact ((continuous_fst.smul continuous_const).add
    (continuous_snd.fst.smul continuous_const)).add
    ((continuous_subtype_val.comp ((reconstruction hc).continuous.comp continuous_snd.snd)).subtype_mk _)

theorem recover_zero (ω : Scalar Ω) :
    (l.recover hc 0 0 ω).val 0 = val Ω (reconstruction hc ω) := by
  simp [recover]

end LocalizedBoundary.Spatial.Lifts
