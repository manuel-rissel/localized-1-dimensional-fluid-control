module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Moments
public import FlowAnalysis.PeriodicCoreField

/-! # Planar fields, steadiness and disjoint supports -/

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

/-- An ordinary smooth divergence-free vector field, extended by zero
outside its chart. -/
structure Supported (O : Set Plane) (u : Plane → Plane) : Prop where
  smooth : ContDiff ℝ ∞ u
  compact : HasCompactSupport u
  inside : tsupport u ⊆ O
  sol : ∀ x, divergence u x = 0

theorem Supported.mono (h : Supported O u) (hs : O ⊆ B) : Supported B u :=
  {h with inside := h.inside.trans hs}

theorem Supported.add (h : Supported O u) (g : Supported O v) : Supported O (u+v) :=
  ⟨h.smooth.add g.smooth,h.compact.add g.compact,
    (tsupport_add _ _).trans (union_subset h.inside g.inside),fun x =>
      (FlowAnalysis.LinearizedReturn.physical_divergence_add h.smooth g.smooth x).trans
        (by rw [h.sol,g.sol,add_zero])⟩

theorem Supported.sub (h : Supported O u) (g : Supported O v) : Supported O (u-v) :=
  ⟨h.smooth.sub g.smooth,h.compact.sub g.compact,
    (tsupport_sub _ _).trans (union_subset h.inside g.inside),fun x =>
      (FlowAnalysis.PeriodicCoreField.divergence_sub h.smooth g.smooth x).trans
        (by rw [h.sol,g.sol,sub_zero])⟩

theorem Supported.smul (h : Supported O u) (a : ℝ) : Supported O (a • u) :=
  ⟨contDiff_const.smul h.smooth,h.compact.smul_left,
    (tsupport_smul_subset_right (fun _ => a) u).trans h.inside,fun x =>
      (FlowAnalysis.PeriodicCoreField.divergence_const_smul h.smooth a x).trans
        (by rw [h.sol,mul_zero])⟩

/-- The scalar curl of projected convection. -/
def conv (u : Plane → Plane) (x : Plane) : ℝ := fderiv ℝ (planarCurl u) x (u x)

def Steady (u : Plane → Plane) : Prop := conv u = 0

theorem curl_add (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    planarCurl (u+v) = planarCurl u + planarCurl v :=
  funext (FlowAnalysis.GlobalVectorCalculus.planarCurl_add hu hv)

theorem curl_smul (a : ℝ) (u : Plane → Plane) : planarCurl (a • u) = a • planarCurl u := by
  funext x
  change fderiv ℝ (a • (fun x => (u x).2)) x e₁ - fderiv ℝ (a • (fun x => (u x).1)) x e₂ =
    a • (fderiv ℝ (fun x => (u x).2) x e₁ - fderiv ℝ (fun x => (u x).1) x e₂)
  rw [fderiv_const_smul_field,fderiv_const_smul_field,smul_sub]
  rfl

theorem conv_smul (a : ℝ) (u : Plane → Plane) : conv (a • u) = (a*a) • conv u := by
  funext x
  rw [conv,curl_smul,fderiv_const_smul_field]
  simp only [Pi.smul_apply,smul_apply,map_smul,smul_smul,conv]

theorem Steady.smul (h : Steady u) (a : ℝ) : Steady (a • u) := by
  unfold Steady at *
  rw [conv_smul,h,smul_zero]

theorem Steady.neg (h : Steady u) : Steady (-u) := by simpa using h.smul (-1)

theorem curl_congr {x : Plane} (h : u =ᶠ[𝓝 x] v) : planarCurl u x = planarCurl v x := by
  have h₁ := h.mono fun _ he => congrArg Prod.fst he
  have h₂ := h.mono fun _ he => congrArg Prod.snd he
  unfold planarCurl FlowAnalysis.PhysicalStress.directional
  rw [Filter.EventuallyEq.fderiv_eq h₁,Filter.EventuallyEq.fderiv_eq h₂]

theorem conv_congr {x : Plane} (h : u =ᶠ[𝓝 x] v) : conv u x = conv v x := by
  have h' : planarCurl u =ᶠ[𝓝 x] planarCurl v := h.eventuallyEq_nhds.mono fun _ he => curl_congr he
  rw [conv,conv,h'.fderiv_eq,h.eq_of_nhds]

theorem Steady.add (h : Steady u) (g : Steady v) (hd : Disjoint (tsupport u) (tsupport v)) :
    Steady (u+v) := by
  funext x
  by_cases hx : x ∈ tsupport u
  · have hv := notMem_tsupport_iff_eventuallyEq.mp (disjoint_left.mp hd hx)
    exact (conv_congr (show (u+v) =ᶠ[𝓝 x] u from by simpa using (EventuallyEq.rfl (f := u)).add hv)).trans
      (congrFun h x)
  · have hu := notMem_tsupport_iff_eventuallyEq.mp hx
    exact (conv_congr (show (u+v) =ᶠ[𝓝 x] v from by simpa using hu.add (EventuallyEq.rfl (f := v)))).trans
      (congrFun g x)

theorem Steady.sub (h : Steady u) (g : Steady v) (hd : Disjoint (tsupport u) (tsupport v)) :
    Steady (u-v) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg (by simpa)

theorem mixed_congr {u' v' : Plane → Plane} {x : Plane} (h : u =ᶠ[𝓝 x] u')
    (g : v =ᶠ[𝓝 x] v') : mixed u v x = mixed u' v' x := by
  have h' : planarCurl u =ᶠ[𝓝 x] planarCurl u' := h.eventuallyEq_nhds.mono fun _ he => curl_congr he
  have g' : planarCurl v =ᶠ[𝓝 x] planarCurl v' := g.eventuallyEq_nhds.mono fun _ he => curl_congr he
  rw [mixed,mixed,h'.fderiv_eq,g'.fderiv_eq,h.eq_of_nhds,g.eq_of_nhds]

/-- The fixed field cancels out of interactions of translated differences. -/
theorem mixed_sub {w : Plane → Plane} (h : Steady w) (hu : Disjoint (tsupport u) (tsupport w))
    (hv : Disjoint (tsupport v) (tsupport w)) : mixed (u-w) (v-w) = mixed u v := by
  funext x
  by_cases hx : x ∈ tsupport w
  · have h₁ := notMem_tsupport_iff_eventuallyEq.mp (disjoint_right.mp hu hx)
    have h₂ := notMem_tsupport_iff_eventuallyEq.mp (disjoint_right.mp hv hx)
    have h₃ := EventuallyEq.rfl (f := w) (l := 𝓝 x)
    rw [mixed_congr (h₁.sub h₃) (h₂.sub h₃),mixed_congr h₁ h₂,zero_sub]
    change conv (-w) x + conv (-w) x = _
    rw [show conv (-w) = 0 from h.neg]
    simp [mixed]
  · have hw := notMem_tsupport_iff_eventuallyEq.mp hx
    exact mixed_congr (by simpa using (EventuallyEq.rfl (f := u)).sub hw)
      (by simpa using (EventuallyEq.rfl (f := v)).sub hw)

end Planar.Interior.TwoDisk
