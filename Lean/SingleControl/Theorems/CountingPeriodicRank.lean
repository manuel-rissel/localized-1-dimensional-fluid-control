module

public import SingleControl.Theorems.CountingPeriodicTop
public import ControlFoundations.AdjointPropagation
public import Mathlib.Analysis.Normed.Group.Quotient

/-! # Finite codimension from the prior periodic transport identity -/

@[expose] public noncomputable section
namespace SingleControl.Counting
open Set Filter FlowAnalysis ControlFoundations
open Planar.TorusCriterion
open RealSmoothSobolev (SmoothField realize)
open AdjointScalar (scalars encode velocity curl)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open SmoothCurlSeparation (lifted realize_mem_lifted closed_lifted)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
local notation "P" => (ℝ × ℝ)

variable {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))} {k : Energy.Forcing}

/-- The existing adjoint transport identity reduces the classes of curls
of arbitrary smooth vector fields to those of a localized linear family
indexed by two real coordinates. No global saturation result is used. -/
theorem periodic_transport (hm : m ≤ 1) (hc : IsClosed (E : Set (Sobolev (m:ℝ))))
    (hs : Energy.Torus.Stable m k E)
    (hz : ∀ v : SmoothField, realize m v ∈ E → physicalMean v = 0)
    (hl : Energy.Torus.Local m E) :
    let M := periodicVorticities hm E
    ∃ d : P →ₗ[ℝ] scalars, ∀ F : SmoothField,
      M.mkQ (smoothImage (curl F)) = M.mkQ (smoothImage (d (physicalMean F))) := by
  have hc' := closed_lifted hc hm
  have he := realize_mem_lifted (A := E) hm
  have hz' (v : SmoothField) (hv : realize 1 v ∈ lifted E hm) := hz v ((he v).mp hv)
  obtain ⟨z,r,hp,_,hl⟩ := hl
  obtain ⟨O,ho,hn,h⟩ := Planar.TorusCriterion.local_sources hc' (hs.pull hm) hz' (z := z) hp
    (fun u hu hU => (he _).mpr (hl u hu hU))
  let d := NormalizedLocalizedBump.ofOpen ho hn
  refine ⟨curl.comp (AdjointMean.bump d),fun F => ?_⟩
  apply (Submodule.Quotient.eq (periodicVorticities hm E)).mpr
  rw [← map_sub,periodic_smooth,← he]
  apply (Separation.mem_iff_all_annihilators_vanish _ hc' _).mpr
  intro L hL
  rw [map_sub,map_sub,map_sub,sub_eq_zero]
  exact AdjointPropagation.constant_derivative hc' (preserves (hs.pull hm) hz')
    hz' ho hn h d L hL F

/-- An arbitrary smooth periodic scalar is a curl plus a constant. The
constant has zero class under the full periodic inverse curl. -/
theorem scalar_class (hm : m ≤ 1) (q : scalars) :
    let M := periodicVorticities hm E
    M.mkQ (smoothImage q) = M.mkQ (smoothImage (curl (velocity q))) := by
  apply (Submodule.Quotient.eq (periodicVorticities hm E)).mpr
  have he : q - curl (velocity q) = DistributionScalarGroup.constant (AdjointScalar.mean q) := by
    apply Subtype.ext
    funext x
    change q.val x - (curl (velocity q)).val x = AdjointScalar.mean q
    rw [AdjointScalar.curl_velocity,sub_sub_cancel]
  rw [← map_sub,he]
  exact constant_member hm _

private theorem rank_of_dense_image {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ι → X} (hd : DenseRange f) {M : Submodule ℝ X} (hc : IsClosed (M : Set X))
    (A : P →ₗ[ℝ] (X ⧸ M)) (h : ∀ i, M.mkQ (f i) ∈ A.range) :
    Module.Finite ℝ (X ⧸ M) ∧ Module.finrank ℝ (X ⧸ M) ≤ 2 := by
  have hclosed : IsClosed (A.range : Set (X ⧸ M)) := A.range.closed_of_finiteDimensional
  have ha : Function.Surjective A := by
    intro y
    obtain ⟨x,rfl⟩ := M.mkQ_surjective y
    change M.mkQ x ∈ A.range
    exact hd.induction_on x (hclosed.preimage M.continuous_mkQ) h
  exact ⟨Module.Finite.of_surjective A ha,by simpa [Module.finrank_prod]
    using LinearMap.finrank_le_finrank_of_surjective ha⟩

theorem rank_of_transport (hm : m ≤ 1) (hc : IsClosed (E : Set (Sobolev (m:ℝ))))
    (d : P →ₗ[ℝ] scalars)
    (ht : ∀ F : SmoothField, (periodicVorticities hm E).mkQ (smoothImage (curl F)) =
      (periodicVorticities hm E).mkQ (smoothImage (d (physicalMean F)))) :
    let M := periodicVorticities hm E
    Module.Finite ℝ (periodicL2 ⧸ M) ∧ Module.finrank ℝ (periodicL2 ⧸ M) ≤ 2 := by
  let M := periodicVorticities hm E
  have : IsClosed (M : Set periodicL2) := (closed_lifted hc hm).preimage inverseCurl.continuous
  let A := M.mkQ.comp (smoothImage.comp d)
  refine rank_of_dense_image dense_scalars this A ?_
  intro q
  exact ⟨_,((scalar_class (E := E) hm q).trans (ht (velocity q))).symm⟩

/-- A rank bound before the periodic exceptional-set argument. The adjoint
transport proof bounds the rank by two, which also gives the bound by four. -/
theorem periodic_rank (hm : m ≤ 1) (hc : IsClosed (E : Set (Sobolev (m:ℝ))))
    (hs : Energy.Torus.Stable m k E)
    (hz : ∀ v : SmoothField, realize m v ∈ E → physicalMean v = 0)
    (hl : Energy.Torus.Local m E) :
    let M := periodicVorticities hm E
    Module.Finite ℝ (periodicL2 ⧸ M) ∧ Module.finrank ℝ (periodicL2 ⧸ M) ≤ 4 := by
  obtain ⟨d,ht⟩ := periodic_transport hm hc hs hz hl
  obtain ⟨hf,hr⟩ := rank_of_transport hm hc d ht
  exact ⟨hf,hr.trans (by decide)⟩

end SingleControl.Counting
