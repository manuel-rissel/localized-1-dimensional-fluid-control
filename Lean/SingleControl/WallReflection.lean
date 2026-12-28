module
public import SingleControl.WallReflectionCovariance
public import SingleControl.ConstantCurl

/-!
# The from-rest obstruction in the reflection criterion

The velocity is even for the induced orthogonal action by uniqueness.
Its pairing with the constant-curl field therefore vanishes, because the
constant-curl field is odd by uniqueness of stream-function reconstruction.
-/

@[expose] public noncomputable section
namespace SingleControl.Reflection
open LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Set Filter
open Planar.ArcControl
open scoped InnerProductSpace ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ : ℝ → ℝ}

namespace Mirror
variable (S : Mirror)


variable (hm : MeasurePreserving S.act (volume.restrict Ω) (volume.restrict Ω))


theorem velocity_KOne (h : MapsTo S.act Ω Ω) (dom : Domain Ω Γ) :
    S.velocity hm (val Ω (Wall.KOne dom)) = -val Ω (Wall.KOne dom) := by
  let z := Wall.KOne dom
  let v : X Ω := ⟨S.jet hm z.val,S.jet_mem hm h z.val z.property.1,
    S.preserves_solenoidal hm (u := val Ω z) z.property.2⟩
  have hv : curl Ω v = S.scalar hm (curl Ω z) :=
    (curl_agrees v _).mp (S.pull_curl hm h ⟨z.val,z.property.1⟩ ((curl_agrees z _).mpr rfl))
  have hz : ∀ᵐ x ∂volume.restrict Ω, curl Ω z x = 1 := Wall.curl_KOne dom
  have he : v = -z := by
    apply dom.curl_bijective.1
    rw [hv,map_neg]
    apply Lp.ext
    filter_upwards [S.scalar_ae hm (curl Ω z),Lp.coeFn_neg (curl Ω z),hz,
      hm.quasiMeasurePreserving.ae hz] with x hx hy h₁ h₂
    rw [hx,hy,Pi.neg_apply,h₁,h₂]
  exact (congrArg (val Ω) he).trans (map_neg _ _)

end Mirror

namespace Symmetric
variable {S : Mirror} {ν T : ℝ} {α : ℝ → ℝ}
variable (h : Symmetric S p φ) (dom : Domain Ω Γ) (hφ : Continuous φ)

include h hφ in
/-- The symmetry obstruction holds for every physical motion from rest
with zero forcing, with no restriction on its scalar amplitude. -/
theorem obstruction (hν : 0 < ν) (hT : 0 < T) (m : Wall.Motion p φ ν T 0 α)
    (h₀ : m.U 0 = 0) : ⟪m.U T, val Ω (Wall.KOne dom)⟫_ℝ = 0 := by
  have he := S.velocity_inner (S.preserve dom.isOpen h.maps) (m.U T) (val Ω (Wall.KOne dom))
  rw [h.fixed_from_rest dom hφ hν m h₀ (right_mem_Icc.mpr hT.le),
    S.velocity_KOne _ h.maps dom,inner_neg_right] at he
  linarith

include h hφ in
theorem distance_sq (hν : 0 < ν) (hT : 0 < T) (m : Wall.Motion p φ ν T 0 α)
    (h₀ : m.U 0 = 0) :
    ‖m.U T - val Ω (Wall.KOne dom)‖ ^ 2 = ‖m.U T‖ ^ 2 + ‖val Ω (Wall.KOne dom)‖ ^ 2 := by
  rw [norm_sub_sq_real,h.obstruction dom hφ hν hT m h₀,mul_zero,sub_zero]

end Symmetric

/-- Assertion (iv) excludes any arclength reflection satisfying the parity conditions. -/
theorem from_rest_excludes_symmetry (dom : Domain Ω Γ) (hφ : Continuous φ)
    (h : ∃ ν T : ℝ, 0 < ν ∧ 0 < T ∧
      ∃ (α : ℝ → ℝ) (u : Wall.Motion p φ ν T 0 α),
        ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo 0 T ∧
        (∫ t in (0:ℝ)..T, α t) = 0 ∧ u.U 0 = 0 ∧ ⟪u.U T, val Ω (Wall.KOne dom)⟫_ℝ ≠ 0) :
    ∀ S, ¬ Symmetric S p φ := by
  obtain ⟨ν,T,hν,hT,α,u,_,_,_,_,h₀,he⟩ := h
  exact fun _ hs => he (hs.obstruction dom hφ hν hT u h₀)

end SingleControl.Reflection
