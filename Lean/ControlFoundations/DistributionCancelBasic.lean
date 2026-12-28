module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionLocal
public import ControlFoundations.DistributionSkew
public import ControlFoundations.AdjointScalarTransport
public import FlowAnalysis.LinearizedVorticityOperator

/-!
# Smooth vector tests and the gradient of a periodic distribution

A quarter-turn converts divergence to curl. The weak gradient can thus
be tested directly against arbitrary smooth vector fields.
-/

@[expose] public section
noncomputable section

namespace ControlFoundations.DistributionCancel

open Set FlowAnalysis RealSmoothSobolev TorusFourier PhysicalPhaseSpace
open PhysicalMean PhysicalMeanZeroDensity GlobalVectorCalculus LinearizedVorticity
open LinearizedProjectionBounds LinearizedVorticityOperator
open AdjointScalar AdjointSpatial DistributionSkew DistributionAffine

abbrev Plane := ℝ × ℝ
variable {ω : Set Torus} {ψ : scalars →ₗ[ℝ] ℝ} {l : Plane →ₗ[ℝ] ℝ}

def rotate : SmoothField →ₗ[ℝ] SmoothField where
  toFun F := ⟨fun p => quarterTurn ((F : Plane → Plane) p), quarterTurn_contDiff (smooth F),
      fun p k => congrArg quarterTurn (periodic F p k)⟩
  map_add' F G := Subtype.ext (funext fun p =>
    map_add quarterTurnCLM ((F : Plane → Plane) p) ((G : Plane → Plane) p))
  map_smul' c F := Subtype.ext (funext fun p => map_smul quarterTurnCLM c ((F : Plane → Plane) p))

theorem rotate_apply (F : SmoothField) (p : Plane) :
    (rotate F : Plane → Plane) p = quarterTurn ((F : Plane → Plane) p) := rfl

theorem rotate_rotate (F : SmoothField) : rotate (rotate F) = -F := by
  apply Subtype.ext
  funext x
  rw [rotate_apply,rotate_apply]
  rfl

theorem rotate_neg_rotate (F : SmoothField) : rotate (-rotate F) = F := by
  rw [map_neg,rotate_rotate,neg_neg]

theorem mean_rotate (F : SmoothField) :
    physicalMean (rotate F) = quarterTurn (physicalMean F) :=
  quarterTurnCLM.integral_comp_comm (continuous_integrable F (smooth F).continuous)

theorem support_rotate (F : SmoothField) : support (rotate F) ⊆ support F := by
  apply support_descend _ (support_closed _)
  refine Subset.trans ?_ (support_lift F)
  apply closure_mono
  intro x hx he
  apply hx
  change quarterTurnCLM ((F : Plane → Plane) x) = 0
  rw [he,map_zero]

theorem curl_rotate (F : SmoothField) (p : Plane) :
    (curl (rotate F) : Plane → ℝ) p = PhysicalStress.divergence F p := by
  change PhysicalStress.directional (fun x => ((F : Plane → Plane) x).1) (1,0) p -
    PhysicalStress.directional (fun x => -((F : Plane → Plane) x).2) (0,1) p = _
  simp only [PhysicalStress.directional, fderiv_fun_neg, neg_apply,
    sub_neg_eq_add, PhysicalStress.divergence]

/-- Pair the weak gradient of ψ against a vector field. -/
def gradient (ψ : scalars →ₗ[ℝ] ℝ) : SmoothField →ₗ[ℝ] ℝ :=
  -(ψ.comp (curl.comp rotate))

theorem gradient_apply (ψ : scalars →ₗ[ℝ] ℝ) (F : SmoothField) :
    gradient ψ F = -ψ (curl (rotate F)) := rfl

theorem gradient_local (hψ : Local ω ψ l) (F : SmoothField) (hF : support F ⊆ ω) :
    gradient ψ F = slope l (physicalMean F) := by
  rw [gradient_apply,hψ _ ((support_rotate F).trans hF),mean_rotate,slope_apply]

/-- Conservative transport. For solenoidal Y this is Y · ∇q. -/
def transport (Y : SmoothField) (q : scalars) : scalars :=
  curl (rotate (product q Y))

theorem transport_apply (Y : SmoothField) (q : scalars) (hY : Y ∈ solenoidalFields)
    (p : Plane) : (transport Y q : Plane → ℝ) p = scalarTransport Y q p := by
  have he : (rotate (product q Y) : Plane → Plane) =
      fun x => (q : Plane → ℝ) x • quarterTurn ((Y : Plane → Plane) x) := by
    funext x
    exact map_smul quarterTurnCLM _ _
  rw [transport,curl_apply,he,planarCurl_smul_quarterTurn
    (q.property.1.differentiable (by simp) p) ((smooth Y).differentiable (by simp) p),
    hY p,mul_zero,add_zero]

theorem transport_lie (Y F : SmoothField) (hY : Y ∈ solenoidalFields) :
    transport Y (curl F) = curl (AdjointPush.lie Y F) := by
  apply Subtype.ext
  funext p
  rw [transport_apply _ _ hY,curl_lie Y F hY]

theorem transport_smul (Y : SmoothField) (q : scalars) (a : ℝ) :
    transport (a • Y) q = a • transport Y q := by
  have he : product q (a • Y) = a • product q Y :=
    Subtype.ext (funext fun p => smul_comm ((q : Plane → ℝ) p) a ((Y : Plane → Plane) p))
  rw [transport,he,map_smul,map_smul]
  rfl

end ControlFoundations.DistributionCancel
