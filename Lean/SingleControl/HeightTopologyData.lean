module
public import SingleControl.HeightVariation
public import SingleControl.MomentVariation
public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn

/-! # Relative smooth topology of normalized wall data -/

@[expose] public noncomputable section
namespace SingleControl.HeightTopology
open Set Filter TopologicalSpace Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}

/-- The topology on a fixed support uses all uniform derivative seminorms. -/
def segment (a b : ℝ) : Compacts ℝ := ⟨Icc a b,isCompact_Icc⟩
abbrev Window (a b : ℝ) := 𝓓_{segment a b}(ℝ,ℝ)
abbrev Signal (c : Arcs Ω Γ) := Window 0 c.L

def of_trace {φ : ℝ → ℝ} (hφ : Trace c φ) : Signal c :=
  ⟨φ,hφ.smooth,fun x hx => hφ.off x fun h => hx (Ioo_subset_Icc_self h)⟩

theorem signal_trace (φ : Signal c) : Trace c φ := by
  have hl : EqOn (⇑φ) 0 (Iio 0) :=
    fun _ hx => φ.zero_on_compl fun h => (not_le.mpr hx) h.1
  have hr : EqOn (⇑φ) 0 (Ioi c.L) :=
    fun _ hx => φ.zero_on_compl fun h => (not_le.mpr hx) h.2
  have hl' := hl.closure φ.continuous continuous_const
  have hr' := hr.closure φ.continuous continuous_const
  rw [closure_Iio] at hl'
  rw [closure_Ioi] at hr'
  refine ⟨φ.contDiff,fun x hx => ?_⟩
  rcases le_or_gt x 0 with h|h
  · exact hl' h
  exact hr' (le_of_not_gt fun h' => hx ⟨h,h'⟩)

def inlet (p : Densities c) : Signal c := of_trace (inlet_trace p)

def outlet (p : Densities c) : Window c.d c.e :=
  ⟨p.v,p.smooth_v,fun x hx => p.out_off x fun h => hx (Ioo_subset_Icc_self h)⟩

def profiles (p : Densities c) := (inlet p,outlet p)

/-- Both components remain positive on their open interval and normalized
to mass one, since the topology is induced on the actual density type. -/
scoped instance densityTopology : TopologicalSpace (Densities c) :=
  TopologicalSpace.induced profiles inferInstance

theorem continuous_profiles : Continuous (profiles (c := c)) := continuous_induced_dom

theorem continuous_inlet : Continuous (inlet (c := c)) := continuous_profiles.fst
theorem continuous_outlet : Continuous (outlet (c := c)) := continuous_profiles.snd

def slope (c : Arcs Ω Γ) : Signal c →L[ℝ] Signal c :=
  (ContDiffMapSupportedIn.postcompCLM (ContinuousLinearMap.apply ℝ ℝ (1:ℝ))).comp
    (ContDiffMapSupportedIn.fderivCLM ℝ ⊤ ⊤)

theorem slope_eq (φ : Signal c) (x : ℝ) : slope c φ x = deriv φ x := by
  change ((ContDiffMapSupportedIn.fderivCLM ℝ ⊤ ⊤ φ) x) 1 = _
  rw [ContDiffMapSupportedIn.fderivCLM_apply_of_le ℝ _ le_top]
  rfl

theorem continuous_slope : Continuous (fun z : Densities c × ℝ => deriv z.1.u z.2) := by
  have h := (((slope c).continuous.comp continuous_inlet).comp
    (continuous_fst (X := Densities c) (Y := ℝ))).eval continuous_snd
  exact h.congr fun _ => slope_eq _ _

theorem continuous_speed : Continuous (fun z : Densities c × ℝ => z.1.u z.2) :=
  (continuous_inlet.comp continuous_fst).eval continuous_snd

theorem continuous_trace : Continuous (fun z : Signal c × ℝ => z.1 z.2) :=
  continuous_fst.eval continuous_snd

end SingleControl.HeightTopology
