module
public import SingleControl.EndpointRankControl
public import SingleControl.InteriorFamilies
public import SingleControl.WallDomain

/-! # Uniform steering in the two spaces of smooth coefficients -/

@[expose] public noncomputable section
namespace SingleControl.EndpointRank
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open scoped Topology ContDiff

variable {Ω Γ ω₀ : Set Plane} {z : Plane} {r ν a T : ℝ}
  {x : H Ω} {F : ℝ → H Ω} {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ}

/-- The interior endpoint relation with the prescribed field. -/
def interiorEnd (Ω : Set Plane) (hr : 0 < r) (z : Plane) (ν a T : ℝ)
    (x : H Ω) (F : ℝ → H Ω) (u : space a T false) (y : X Ω) : Prop :=
  Interior.Solves Ω ν T x (fun t => F t + u.val t • Interior.field Ω hr z) y

/-- The boundary coefficient prescribes both traces, with zero time integral. -/
def wallEnd (p : Densities c) (φ : ℝ → ℝ) (ν a T : ℝ) (x : H Ω)
    (F : ℝ → H Ω) (u : space a T true) (y : X Ω) : Prop :=
  Wall.Ends p φ ν T x F u.val y

/-- Theorem 2.1 supplies the continuous families needed for the rank argument. -/
theorem interior_steering (d : Interior.SmoothDomain Ω) (hsub : ω₀ ⊆ Ω)
    (hr : 0 < r) (hω : Interior.ClosedDisk z (3*r) ⊆ ω₀)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) (hx : Interior.Orthogonal Ω x)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) :
    Steering (A := Coeff a T false) (weaken a T false) (interiorEnd Ω hr z ν a T x F) := by
  intro V hV δ hδ
  let : CompactSpace V := isCompact_iff_compactSpace.mp hV
  let Y : C(V,X Ω) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨α,U,hs,hj,⟨J,_,hi,ht⟩,hu,he⟩ :=
    Interior.interior_families d hsub hr hω hν ha.le hat hx hf Y hδ
  let f : V → space a T false := fun v =>
    bundle (α v) (hs v) ((ht v).trans hi) (by simp)
  exact ⟨f, continuous_weaken f hj, fun v => ⟨U v,hu v,he v⟩⟩

/-- The uniform approximation assertion of Theorem 7.1 (iii), for fixed
data. This is the only controllability input needed for general profiles. -/
def WallFamilies (p : Densities c) (φ : ℝ → ℝ) (ν a T : ℝ) (x : H Ω) (F : ℝ → H Ω) : Prop :=
  ∀ V : Set (X Ω), IsCompact V → ∀ δ : ℝ, 0 < δ →
    ∃ α : V → ℝ → ℝ, Wall.Family V T a 1 α ∧
      ∀ v : V, ∃ y, Wall.Ends p φ ν T x F (α v) y ∧ ‖y - v.val‖ < δ

/-- No derivative of the selector with respect to its parameter is needed. -/
theorem wall_steering (ha : 0 < a) (h : WallFamilies p φ ν a T x F) :
    Steering (A := Coeff a T true) (weaken a T true) (wallEnd p φ ν a T x F) := by
  intro V hv δ hδ
  obtain ⟨α,hα,he⟩ := h V hv δ hδ
  let f : V → space a T true := fun v =>
    bundle (α v) (hα.valid v).smooth (hα.valid v).support
      (fun _ => (window_integral ha.le (hα.valid v).smooth.continuous
        (hα.valid v).support).trans (hα.valid v).zero)
  exact ⟨f,continuous_weaken f hα.joint,he⟩

/-- In particular the standard profile satisfies the required assertion
for every admissible choice of inlet and outlet densities. -/
theorem standard_families (dom : Domain Ω Γ) (p : Densities c)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) (hx : Interior.Orthogonal Ω x)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) :
    WallFamilies p p.u ν a T x F := by
  have d : Interior.SmoothDomain Ω :=
    ⟨dom.isOpen,dom.bounded,dom.nonempty,dom.simplyConnected,dom.smooth⟩
  have hx' := (Interior.orthogonal_iff d x).mp hx
  have hf' : MemLp F 2 (volume.restrict (Icc 0 T)) := by
    rwa [← restrict_Ioo_eq_restrict_Icc]
  let f : Reset.Drive Ω T := hf'.toLp F
  have hF : ⇑f =ᵐ[volume.restrict (Ioo 0 T)] F := by
    rw [restrict_Ioo_eq_restrict_Icc]
    exact hf'.coeFn_toLp
  intro V hv δ hδ
  obtain ⟨α,hα,γ,hγ,hu⟩ := Wall.one_boundary_profile_simultaneous dom p
    hν ha.le hat hδ zero_lt_one ‖x‖ hv (isCompact_singleton (x := f))
  obtain ⟨U,hU⟩ := hu x hx' le_rfl f (mem_singleton f) F hF
  exact ⟨α,hα,fun v => ⟨U v,(hU v).1,((hU v).2.trans_lt hγ)⟩⟩

end SingleControl.EndpointRank
