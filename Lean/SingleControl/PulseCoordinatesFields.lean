module
public import SingleControl.ImpulseDataLimit
public import Boundary.BoundedMultiplier

/-! # Concrete drift fields on the closed fluid domain -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseData.Coordinates
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.ImpulseGeneral (Fields)
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {η : Type} {V : Plane → Plane} {W : η → Plane → Plane}
local notation "μ" => volume.restrict Ω

theorem vector_continuous (h : ContinuousOn V (closure Ω)) :
    ContinuousOn (fun x => vector (V x)) (closure Ω) :=
  vectorEquiv.continuous.comp_continuousOn h

theorem spatial_mem (dom : Domain Ω Γ) (h : ContinuousOn V (closure Ω)) :
    MemLp (fun x => vector (V x)) 2 μ :=
  (vector_continuous h).memLp_of_subset_isCompact dom.bounded.isCompact_closure
    dom.isOpen.measurableSet subset_closure

def spatial (dom : Domain Ω Γ) (h : ContinuousOn V (closure Ω)) : H Ω :=
  (spatial_mem dom h).toLp _

theorem spatial_ae (dom : Domain Ω Γ) (h : ContinuousOn V (closure Ω)) :
    ⇑(spatial dom h) =ᵐ[μ] fun x => vector (V x) := (spatial_mem dom h).coeFn_toLp

theorem multiplication (dom : Domain Ω Γ) (h : ContinuousOn V (closure Ω)) :
    ∃ M : Scalar Ω →L[ℝ] H Ω, ∀ z, ⇑(M z) =ᵐ[μ] fun x => z x • vector (V x) := by
  obtain ⟨C,hC⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (vector_continuous h)
  have hb : ∀ᵐ x ∂μ, ‖spatial dom h x‖ ≤ C := by
    filter_upwards [spatial_ae dom h,ae_restrict_mem dom.isOpen.measurableSet] with x he hx
    rw [he]
    exact hC x (subset_closure hx)
  obtain ⟨M,hm⟩ := bounded_multiplier (u := spatial dom h) ⟨C,hb⟩
  refine ⟨M,fun z => ?_⟩
  filter_upwards [hm z,spatial_ae dom h] with x hz he
  rw [hz,he]

def fields (dom : Domain Ω Γ) (h : ∀ j, ContinuousOn (W j) (closure Ω)) : Fields Ω η where
  value := W
  op j := (multiplication dom (h j)).choose
  acts j := (multiplication dom (h j)).choose_spec

theorem fields_value (dom : Domain Ω Γ) (h : ∀ j, ContinuousOn (W j) (closure Ω)) :
    (fields dom h).value = W := rfl

def samples (dom : Domain Ω Γ) (h : ∀ j, ContinuousOn (W j) (closure Ω)) (j : η) : H Ω :=
  spatial dom (h j)

/-- Use the actual span in spatial L². No independence hypothesis on the
velocity and the generators of the drift is needed. -/
def space (Y : H Ω) (Z : η → H Ω) : Submodule ℝ (H Ω) :=
  Submodule.span ℝ (insert Y (range Z))

instance finite [Finite η] (Y : H Ω) (Z : η → H Ω) :
    FiniteDimensional ℝ (space Y Z) :=
  FiniteDimensional.span_of_finite ℝ ((finite_range Z).insert Y)

def normal (Y : H Ω) (Z : η → H Ω) : space Y Z :=
  ⟨Y,Submodule.subset_span (mem_insert _ _)⟩

def generator (Y : H Ω) (Z : η → H Ω) (j : η) : space Y Z :=
  ⟨Z j,Submodule.subset_span (mem_insert_of_mem _ (mem_range_self j))⟩

theorem normal_value (Y : H Ω) (Z : η → H Ω) :
    (space Y Z).subtype (normal Y Z) = Y := rfl

theorem generator_value (Y : H Ω) (Z : η → H Ω) (j : η) :
    (space Y Z).subtype (generator Y Z j) = Z j := rfl

theorem values (dom : Domain Ω Γ) (Y : H Ω) (h : ∀ j, ContinuousOn (W j) (closure Ω))
    (j : η) :
    ⇑((space Y (samples dom h)).subtype (generator Y (samples dom h) j)) =ᵐ[μ]
      fun x => vector ((fields dom h).value j x) :=
  spatial_ae dom (h j)

theorem regular_span {Y : H Ω} {Z : η → H Ω}
    (hY : ∃ f : Plane → Vec, ContinuousOn f (closure Ω) ∧ ⇑Y =ᵐ[μ] f)
    (hZ : ∀ j, ∃ f : Plane → Vec, ContinuousOn f (closure Ω) ∧ ⇑(Z j) =ᵐ[μ] f) :
    Regular (space Y Z).subtype := by
  rintro ⟨v,hv⟩
  refine Submodule.span_induction (p := fun (u : H Ω) _ =>
    ∃ f : Plane → Vec, ContinuousOn f (closure Ω) ∧ ⇑u =ᵐ[μ] f) ?_ ?_ ?_ ?_ hv
  · rintro _ (rfl|⟨j,rfl⟩)
    · exact hY
    · exact hZ j
  · exact ⟨0,continuousOn_const,Lp.coeFn_zero _ _ _⟩
  · rintro x y _ _ ⟨f,hf,hx⟩ ⟨g,hg,hy⟩
    refine ⟨f+g,hf.add hg,?_⟩
    filter_upwards [Lp.coeFn_add x y,hx,hy] with z he hz hw
    rw [he,Pi.add_apply,hz,hw,Pi.add_apply]
  · rintro a x _ ⟨f,hf,hx⟩
    refine ⟨a • f,continuousOn_const.smul hf,?_⟩
    filter_upwards [Lp.coeFn_smul a x,hx] with z he hz
    rw [he,Pi.smul_apply,hz,Pi.smul_apply]

theorem regular (dom : Domain Ω Γ) {Y : H Ω} (hv : ContinuousOn V (closure Ω))
    (he : ⇑Y =ᵐ[μ] fun x => vector (V x)) (h : ∀ j, ContinuousOn (W j) (closure Ω)) :
    Regular (space Y (samples dom h)).subtype :=
  regular_span ⟨_,vector_continuous hv,he⟩ fun j => ⟨_,vector_continuous (h j),spatial_ae dom (h j)⟩

theorem smooth (dom : Domain Ω Γ) (hv : ContDiffOn ℝ ∞ V (closure Ω))
    (h : ∀ j, ContDiffOn ℝ ∞ (W j) (closure Ω)) :
    Regular (space (spatial dom hv.continuousOn) (samples dom (fun j => (h j).continuousOn))).subtype :=
  regular dom hv.continuousOn (spatial_ae dom hv.continuousOn) (fun j => (h j).continuousOn)

end SingleControl.ImpulseData.Coordinates
