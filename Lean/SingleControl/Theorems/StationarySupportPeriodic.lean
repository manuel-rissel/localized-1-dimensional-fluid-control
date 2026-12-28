module
public import SingleControl.Theorems.StationarySupportSources
public import SingleControl.Theorems.RankTransport
public import SingleControl.Theorems.ConstantCount

/-! # Stationary interactions and the scalar quotient on the torus -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.StationarySupport
open Set FlowAnalysis ControlFoundations Planar.FourierControl Planar.TorusCriterion
open RealSmoothSobolev (SmoothField realize)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalObservations (strong)
open TorusSobolev (Sobolev)
open LocalTorusForcing (toTorus)
open SmoothCurlSeparation (lifted realize_mem_lifted closed_lifted preserves_lifted)
open AdjointScalar (scalars velocity)
open SingleControl.Counting
attribute [local irreducible] TorusSobolev.HasOrder

variable {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))} {z : ℝ × ℝ} {r : ℝ}

open DistributionAffine (scalarSupport)

/-- Every scalar class is represented by a smooth scalar supported in
the original disk. A single linear family of two parameters suffices. -/
theorem periodic_classes (h : Stationary.Periodic.Mix m A) (hm : m ≤ 1)
    (hA : A ≤ (strong m).topologicalClosure) (hc : IsClosed (A : Set (Sobolev (m:ℝ))))
    (hp : 0 < r) (hl : ∀ u : SmoothField, u ∈ solenoidalFields →
      supportedIn u (toTorus '' disk z r) → realize m (B u) ∈ A) :
    let M := periodicVorticities hm A
    ∃ P : (ℝ × ℝ) →ₗ[ℝ] scalars, (∀ a, scalarSupport (P a) ⊆ toTorus '' disk z r) ∧
      Function.Surjective (M.mkQ.comp (smoothImage.comp P)) := by
  intro M
  obtain ⟨O,ho,hz,hi,hlocal⟩ := sources_in h hm hA hc hp hl
  have hn : O.Nonempty := ⟨_,hz⟩
  let d := NormalizedLocalizedBump.ofOpen ho hn
  have hcM : IsClosed (M : Set periodicL2) := (closed_lifted hc hm).preimage inverseCurl.continuous
  have hM (q : scalars) : smoothImage q ∈ M ↔ realize 1 (velocity q) ∈ lifted A hm :=
    (periodic_smooth hm q).trans (realize_mem_lifted hm _).symm
  refine ⟨RankTransport.family d,fun a =>
    (DistributionSkew.scalarSupport_curl _).trans ((AdjointMean.bump_support d a).trans hi),?_⟩
  intro x
  obtain ⟨f,rfl⟩ := M.mkQ_surjective x
  have hcN : IsClosed (RankTransport.periodicSpace M d : Set periodicL2) :=
    RankTransport.enlarged_closed hcM _
  change f ∈ RankTransport.periodicSpace M d
  refine dense_scalars.induction_on f hcN ?_
  intro q
  change M.mkQ (smoothImage q) ∈ (M.mkQ.comp (smoothImage.comp (RankTransport.family d))).range
  rw [scalar_class (E := A) hm q]
  exact RankTransport.cover_by_support hcM hM (preserves_lifted (h.preserves hA) hm)
    hlocal ho hn d (velocity q)

/-- The signed support proof gives the finite rank used for the count
and removal of the exceptional torus points. -/
theorem torus (hm : m ≤ 1) (hA : A ≤ (strong m).topologicalClosure)
    (hc : IsClosed (A : Set (Sobolev (m:ℝ)))) (h : Stationary.Periodic.Mix m A)
    (hl : Energy.Torus.Local m A) :
    let M := periodicVorticities hm A
    let r := Module.finrank ℝ (periodicL2 ⧸ M)
    Module.Finite ℝ (periodicL2 ⧸ M) ∧ r ≤ 2 ∧
      (exceptionalTorus A).Finite ∧ (exceptionalTorus A).ncard ≤ 2*r ∧
      M = ⊤ ∧ A = (strong m).topologicalClosure := by
  obtain ⟨z,r,hp,_,hlocal⟩ := hl
  obtain ⟨P,_,ht⟩ := periodic_classes h hm hA hc hp hlocal
  have hf := Module.Finite.of_surjective _ ht
  have hr : Module.finrank ℝ (periodicL2 ⧸ periodicVorticities hm A) ≤ 2 := by
    simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_surjective ht
  obtain ⟨he,hn⟩ := h.count hm hA hc
  have hs := periodic_top hm hc he
  exact ⟨hf,hr,he,hn,hs,le_antisymm hA
    (Submodule.topologicalClosure_minimal _ (periodic_reconstruction hm hs) hc)⟩

end SingleControl.Theorems.StationarySupport
