module
public import SingleControl.TorusStressDisk
public import SingleControl.InteriorBridgeTorus

/-! # Local Biot–Savart on the periodic chart and its action on convection -/

@[expose] public noncomputable section
namespace SingleControl.TorusStress
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis ControlFoundations Planar.FourierControl Planar.TorusCriterion
open RealSmoothSobolev (SmoothField realize)
open PhysicalPhaseSpace (solenoidalFields)
open TorusSobolev (Sobolev)
open ControlFoundations.SmoothCurlSeparation (lifted realize_mem_lifted closed_lifted)
open Planar.Interior Shifts Moments WallEvolution
open LocalTorusForcing (toTorus)
open TwoDisk (Supported conv)
open scoped Topology ContDiff InnerProductSpace
attribute [local irreducible] TorusSobolev.HasOrder
variable {D O : Set Spatial.Plane} {z : Spatial.Plane} {r : ℝ}
  {u : Spatial.Plane → Spatial.Plane} {A : Submodule ℝ H1}
  {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))}

local instance : CompleteSpace H1 := TorusSobolev.completeSpace_of_nonneg (Nat.cast_nonneg (1:ℕ))

/-- The H¹ velocity of a scalar in L² of the chart, extended by zero
and periodized. The inverse curl on the torus kills the constant mode. -/
def recoverL2 (h : Flat D) : Scalar D →L[ℝ] H1 :=
  (recover h).extend (TestSpace D).subtypeL

theorem recover_test (h : Flat D) (f : TestSpace D) :
    recoverL2 h f.val = recover h f :=
  (recover h).extend_eq (testSpace_dense h.isOpen) isUniformEmbedding_subtype_val.isUniformInducing f

theorem conv_support (u : Spatial.Plane → Spatial.Plane) :
    tsupport (conv u) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra he
  exact hx (by rw [conv,image_eq_zero_of_notMem_tsupport he,map_zero])

theorem conv_rep (hu : Supported D u) : ∃ q : TestSpace D, representative D q = conv u := by
  have hd : ContDiff ℝ ∞ (conv u) :=
    ((GlobalVectorCalculus.planarCurl_contDiff hu.smooth).fderiv_right (by simp)).clm_apply hu.smooth
  have hc := hu.compact.of_isClosed_subset (isClosed_tsupport _) (conv_support u)
  have hm : MemLp (conv u) 2 (volume.restrict D) := hd.continuous.memLp_of_hasCompactSupport hc
  have hr : LocalizedBoundary.Represents (hm.toLp (conv u)) (conv u) :=
    ⟨hd,hc,(conv_support u).trans hu.inside,hm.coeFn_toLp.symm⟩
  exact ⟨⟨_,_,hr⟩,(representative_represents _).unique hr⟩

theorem recover_conv (h : Flat D) (hu : Supported D u) (q : TestSpace D)
    (he : representative D q = conv u) :
    recoverL2 h q.val = realize 1 (B (wrap hu)) := by
  rw [recover_test]
  apply recovered h q (B_sol _) (B_mean (wrap_sol hu))
  rw [he]
  have hp := h.rep hu
  apply scalar_of_chart h _ ((conv_support u).trans hu.inside)
  · intro x hx
    rw [curl_B_at (wrap_sol hu),conv,(hp.away hx).eq_of_nhds,Pi.zero_apply,map_zero]
  · intro x hx
    rw [curl_B_at (wrap_sol hu)]
    exact TwoDisk.conv_congr (hp.near h.isOpen hx)

def pull (h : Flat D) : X D →L[ℝ] H1 := (recoverL2 h).comp (curl D)

def Convections (E : Submodule ℝ (Sobolev (m:ℝ))) (D : Set Spatial.Plane) : Prop :=
  ∀ U : SmoothField, U ∈ solenoidalFields → supportedIn U (toTorus '' D) → realize m (B U) ∈ E

end SingleControl.TorusStress
