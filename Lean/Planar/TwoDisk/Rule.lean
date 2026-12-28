module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Orbit

/-! # Corollary 4.5, the bounded-domain rotation rule -/

@[expose] public noncomputable section
namespace Planar.Interior.TwoDisk
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts Moments Metric
open FlowAnalysis.PhysicalStress (divergence clm_apply_coordinates)
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
variable {u v : Plane → Plane} {f g : Plane → ℝ} {c p z : Plane} {r b ρ R L : ℝ}
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)
open FlowAnalysis.GlobalVectorCalculus (planarCurl_contDiff planarCurl_tsupport_subset)
variable {O B : Set Plane} {a t s : ℝ}

open Passage
open scoped ComplexConjugate Real
variable {q d α β y w : ℂ} {x : Plane}
local notation "τ" => Planar.Rotations.turn
open WallEvolution
variable {dom : Domain Ω Γ} {E : Submodule ℝ (X Ω)} {V W : Data Ω}
local notation "μ" => volume.restrict Ω

variable {D : Data Ω}

theorem unit_rotation (hc : IsClosed (E : Set (X Ω))) (hstable : Returns.Stable (rule dom) E)
    (hV : V ∈ valid dom) (hu : Velocity dom V u) (hu' : ContDiff ℝ ∞ u)
    (hr : 0 < r) (hz : disk (χ q) r ⊆ Ω) (hcore : Core u q r 1)
    (hv : Supported (disk (χ q) r) v) (hs : Steady v) (hd : Separates v q)
    (he : u+v ∈ wall E) (hb : convection dom V ∈ E) (hα : ‖α‖ = 1) :
    u + rotate q α v ∈ wall E := by
  obtain ⟨D,hD,hD'⟩ := valid_advection hV hV
  obtain ⟨Z,hZ⟩ := turns_exist dom hv hr hz
  have hy := hZ.orbit hv hr hz hs hV hu hu' hcore hD hD'
  have h₀ : state dom ((plus V Z).q 0) ∈ E := by
    apply (wall_iff (hZ.velocity hv hr hz hu 0)).mp
    rwa [phase_zero,rotate_one]
  have hforce : state dom D ∈ E := by rw [state,hD']; exact hb
  obtain ⟨a,b,hab,hi,hsep⟩ := hd.interval hv.compact
  have h := periodic_return_rule hy (by positivity) hc hstable h₀ hforce hab hi
    (fun s h => hZ.difference hv hr hz hs (hsep s h)) α.arg
  have he' := (wall_iff (hZ.velocity hv hr hz hu α.arg)).mpr h
  rwa [phase_arg hα] at he'

/-- Corollary 4.5 on bounded domains. The base state may extend
up to the wall and need not be steady. -/
theorem local_rotation_rule (hc : IsClosed (E : Set (X Ω))) (hstable : Returns.Stable (rule dom) E)
    (hV : V ∈ valid dom) (hu : Velocity dom V u) (hu' : ContDiff ℝ ∞ u)
    (hr : 0 < r) (hz : disk (χ q) r ⊆ Ω) (hcore : Core u q r a) (ha : a ≠ 0)
    (hv : Supported (disk (χ q) r) v) (hs : Steady v) (hd : Separates v q)
    (he : u+v ∈ wall E) (hb : convection dom V ∈ E) (hα : ‖α‖ = 1) :
    u + rotate q α v ∈ wall E := by
  have hsum := (wall E).smul_mem a⁻¹ he
  rw [smul_add] at hsum
  have hB : convection dom (a⁻¹ • V) ∈ E := by rw [convection_smul]; exact E.smul_mem _ hb
  have h := unit_rotation hc hstable ((valid dom).smul_mem _ hV) (velocity_smul hu a⁻¹)
    (contDiff_const.smul hu') hr hz (hcore.unit ha) (hv.smul _) (hs.smul _) (hd.smul _)
    hsum hB hα
  rw [rotate_smul,← smul_add] at h
  simpa only [smul_smul,mul_inv_cancel₀ ha,one_smul] using (wall E).smul_mem a h

/-- The shared rotation consequence used in the geometry of Section 5. -/
def Rotates (O : Set Plane) (A : Submodule ℝ (Plane → Plane)) : Prop :=
  ∀ ⦃u v : Plane → Plane⦄ ⦃q : ℂ⦄ ⦃r a : ℝ⦄, Supported O u → Steady u →
    0 < r → disk (χ q) r ⊆ O → Core u q r a → a ≠ 0 →
    Supported (disk (χ q) r) v → Steady v → Separates v q →
    u + v ∈ A → ∀ ⦃α : ℂ⦄, ‖α‖ = 1 → u + rotate q α v ∈ A

theorem wall_rotates (hc : IsClosed (E : Set (X Ω))) (hstable : Returns.Stable (rule dom) E) :
    Rotates Ω (wall E) := by
  intro u v q r a hu hsu hr hz hcore ha hv hs hd he α hα
  obtain ⟨V,hV,hvel,hcurl⟩ := hu.realize dom
  refine local_rotation_rule hc hstable hV hvel hu.smooth hr hz hcore ha hv hs hd he ?_ hα
  rw [convection,supported_self hV hu hcurl hsu,map_zero]
  exact E.zero_mem

end Planar.Interior.TwoDisk
