module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Invariance

/-! # Rigid cores and uniform support of rotating fields -/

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

/-- Angular velocity `a` in the disk with centre `q` and radius `r`. -/
def Core (u : Plane → Plane) (q : ℂ) (r a : ℝ) : Prop :=
  EqOn u (fun x => a • J (x-χ q)) (disk (χ q) r)

theorem Core.smul (h : Core u q r a) (b : ℝ) : Core (b • u) q r (b*a) := by
  intro x hx
  rw [Pi.smul_apply,h hx,smul_smul]

theorem Core.unit (h : Core u q r a) (ha : a ≠ 0) : Core (a⁻¹ • u) q r 1 := by
  simpa only [inv_mul_cancel₀ ha] using h.smul a⁻¹

theorem Core.rigid (h : Core u q r 1) (hx : x ∈ disk (χ q) r) : u x = J (x-χ q) := by
  simpa only [one_smul] using h hx

theorem spin_J (α : ℂ) (x : Plane) : spin α (J x) = J (spin α x) := by
  rw [spin_coords,spin_coords]
  simp only [J,Prod.mk.injEq]
  constructor <;> ring

theorem pivot_sub (d α : ℂ) (x z : Plane) :
    pivot d α x - pivot d α z = spin α (x-z) := by
  rw [pivot,pivot,add_sub_add_left_eq_sub,← map_sub,sub_sub_sub_cancel_right]

theorem Core.rotate (hu : Core u q r a) (hr : 0 < r) (d : ℂ) (h : ‖α‖ = 1) :
    Core (rotate d α u) (τ d α q) r a := by
  intro x hx
  have he : pivot d α (χ q) = χ (τ d α q) := by rw [pivot_eq,ContinuousLinearEquiv.symm_apply_apply]
  rw [← he] at hx ⊢
  have hm := turn_mem (show ‖conj α‖ = 1 by rw [Complex.norm_conj,h]) d hr hx
  rw [pivot_inverse h] at hm
  rw [TwoDisk.rotate,hu hm,map_smul,spin_J,← pivot_sub,pivot_inverse' h]

theorem Core.congr (hu : Core u q r a) (hv : EqOn v u (disk (χ q) r)) :
    Core v q r a := hv.trans hu

theorem Core.curl (hu : Core u q r 1) (hx : x ∈ disk (χ q) r) :
    planarCurl u x = 2 := by
  have h : u =ᶠ[𝓝 x] fun y => J (y-χ q) :=
    (disk_open _ _).eventually_mem hx |>.mono fun _ hy => hu.rigid hy
  rw [curl_congr h]
  change fderiv ℝ (fun y : Plane => y.1-(χ q).1) x e₁ -
    fderiv ℝ (-(fun y : Plane => y.2-(χ q).2)) x e₂ = 2
  rw [((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub_const (χ q).1).fderiv,
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).sub_const (χ q).2).neg.fderiv]
  norm_num

theorem Core.grad_zero (hu : Core u q r 1) (hz : disk (χ q) r ⊆ O)
    (hf : EqOn (planarCurl u) f O) (hv : tsupport v ⊆ disk (χ q) r) (x : Plane) :
    fderiv ℝ f x (v x) = 0 := by
  by_cases hx : x ∈ tsupport v
  · have he : f =ᶠ[𝓝 x] fun _ => (2:ℝ) :=
      ((disk_open _ _).eventually_mem (hv hx)).mono fun _ hy =>
        (hf (hz hy)).symm.trans (hu.curl hy)
    rw [he.fderiv_eq,fderiv_const_apply]
    rfl
  · rw [image_eq_zero_of_notMem_tsupport hx,map_zero]

theorem closure_disk_small (hr : 0 < r) (hb : r < b) :
    closure (disk p r) ⊆ disk p b := by
  have hc : IsClosed {x | dist (ℭ x) (ℭ p) ≤ r} :=
    isClosed_le ((ℭ).continuous.dist continuous_const) continuous_const
  have hs : disk p r ⊆ {x | dist (ℭ x) (ℭ p) ≤ r} :=
    fun _ hx => ((mem_disk hr).mp hx).le
  exact fun _ hx => (mem_disk (hr.trans hb)).mpr (lt_of_le_of_lt (closure_minimal hs hc hx) hb)

theorem uniform_support (hv : Supported (disk (χ q) r) v) (hr : 0 < r) :
    ∃ K : Set Plane, IsCompact K ∧ K ⊆ disk (χ q) r ∧
      ∀ t, tsupport (rotate q (phase t) v) ⊆ K := by
  obtain ⟨b,hb,hb',hi⟩ := shrink hr hv.compact hv.inside
  have hw : Supported (disk (χ q) b) v := { hv with inside := hi }
  have hB : IsCompact (closure (disk (χ q) b)) := by
    have hc := (isCompact_closedBall (ℭ (χ q)) b).image (χ).continuous
    refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
    intro x hx
    exact ⟨ℭ x, mem_closedBall.mpr ((mem_disk hb).mp hx).le,(χ).apply_symm_apply x⟩
  exact ⟨_,hB,closure_disk_small hb hb',fun t =>
    (hw.turn hb (phase_norm t)).inside.trans subset_closure⟩

end Planar.Interior.TwoDisk
