module
public import SingleControl.PhaseTorus
public import Planar.TorusRotation.Rule

/-! # Stationary interaction and rotation for periodic fields at orders zero and one -/

@[expose] public noncomputable section
namespace SingleControl.Stationary.Periodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic realize_injective)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.RotationEquations (mixed mixed_add mixed_sub)
open ControlFoundations.ScalarForcing (mixed_scale)
open ControlFoundations.AdjointMean (average)
open Planar.TorusCriterion (subinterval backward_linear slope_zero B_deriv tangent)
open SingleControl.Energy.Torus
open CanonicalLinearizedProjection (Family)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
variable {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))} {F : Family}
  {Y Z W U D : ℝ → SmoothField} {v : SmoothField} {s S t a b : ℝ}
  {k : Energy.Forcing}

open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open SmoothCurlSeparation (lifted closed_lifted realize_mem_lifted)
open PhysicalMeanZeroDensity (meanPlane meanPlane_continuous meanPlane_realize)
open Planar.TorusCriterion (B_scale wrap Flat)
open Planar.Interior
variable {u : SmoothField} {x y : Sobolev (m:ℝ)}

theorem path (hu : u ∈ solenoidalFields) (hz : physicalMean u = 0)
    (k : Energy.Forcing) (S : ℝ) : Path k S (fun _ => u) (fun _ => B u) :=
  ⟨stationary _ hu S,fun _ _ => hz,fun _ _ => ⟨B_sol _,B_mean hu⟩,
    (smooth _).comp contDiff_snd,fun _ => continuousOn_const,.inr ⟨B u,rfl⟩⟩


private theorem swapped {W : ℝ → SmoothField} (hw : Linearized (fun _ => u) 0 S W) :
    Linearized (fun _ => -u) 0 S (fun t => W (S-t)) := by
  apply backward_linear
  simp only [neg_neg]
  exact hw

private theorem swap_graph {Z : Type} [TopologicalSpace Z] {P Q : Set (Z × Z)}
    (h : ∀ p ∈ P, Prod.swap p ∈ Q) {x y : Z} (hp : (x,y) ∈ closure P) :
    (y,x) ∈ closure Q :=
  closure_minimal (s := P) (t := Prod.swap ⁻¹' closure Q)
    (fun p hh => subset_closure (h p hh)) (isClosed_closure.preimage continuous_swap) hp

theorem reverse (h : (x,y) ∈ Graph m (fun _ => u) 0 S) :
    (y,x) ∈ Graph m (fun _ => -u) 0 S := by
  unfold Graph at h ⊢
  refine swap_graph ?_ h
  rintro _ ⟨W,hw,h₀,h₁,rfl⟩
  refine ⟨_,swapped hw,?_,?_,?_⟩
  · rwa [sub_zero]
  · rwa [sub_self]
  · rw [sub_zero,sub_self]
    rfl

theorem mean (hA : A ≤ (strong m).topologicalClosure) (hu : realize m u ∈ A) :
    physicalMean u = 0 := by
  rw [← meanPlane_realize m u]
  refine closure_minimal (s := (strong m : Set (Sobolev (m:ℝ)))) (t := {z | meanPlane m z = 0}) ?_
    (isClosed_eq (meanPlane_continuous m) continuous_const) (hA hu)
  intro z hz
  obtain ⟨w,_,hw,rfl⟩ := (mem_strong_iff m _).mp hz
  exact (meanPlane_realize m w).trans hw

theorem onto (hA : A ≤ (strong m).topologicalClosure) (h : Stable m k A)
    (hu : u ∈ solenoidalFields) (he : realize m u ∈ A) (hb : realize m (B u) ∈ A)
    (hS : 0 < S) (y : Sobolev (m:ℝ)) :
    y ∈ A ↔ ∃ x ∈ A, (x,y) ∈ Graph m (fun _ => u) 0 S := by
  have hz := mean hA he
  have hs := left_mem_Icc.mpr hS.le
  constructor
  · intro hy
    have hu' := solenoidalFields.neg_mem hu
    have he' : realize m (-u) ∈ A := by rw [map_neg]; exact A.neg_mem he
    have hb' : realize m (B (-u)) ∈ A := by
      rw [← neg_one_smul ℝ u,B_scale,neg_sq,one_pow,one_smul]
      exact hb
    have hp := path hu' (mean hA he') k S
    obtain ⟨x,hx,_⟩ := linearized_evolution m (driven hp) hs y (hA hy)
    refine ⟨x,h _ hS _ _ hp he' he' (fun _ _ => hb') _ hs _ _ hx hy,?_⟩
    have hg := reverse hx
    simp only [neg_neg] at hg
    exact hg
  rintro ⟨x,hx,hg⟩
  exact h _ hS _ _ (path hu hz k S) he he (fun _ _ => hb) _ hs _ _ hg hx

theorem interaction_rule (hm : m ≤ 1) (hA : A ≤ (strong m).topologicalClosure)
    (hc : IsClosed (A : Set (Sobolev (m:ℝ)))) (h : Stable m k A)
    (hu : u ∈ solenoidalFields) (he : realize m u ∈ A) (hb : realize m (B u) ∈ A)
    (hv : v ∈ solenoidalFields) (hi : realize m v ∈ A) :
    realize m (LinearizedVorticityOperator.mixed u v) ∈ A := by
  have hr := realize_mem_lifted (A := A) hm
  have hz (w : SmoothField) (hw : realize 1 w ∈ lifted A hm) := mean hA ((hr w).mp hw)
  apply (hr _).mp
  rw [LinearizedVorticityOperator.realize_mixed]
  exact mixed_of_returns (closed_lifted hc hm) (h.pull hm) hz u v hu hv
    (by rw [← realize_B]; exact (hr _).mpr hb) ((hr _).mpr he) ((hr _).mpr hi)

theorem rotation (hm : m ≤ 1) (hc : IsClosed (A : Set (Sobolev (m:ℝ)))) (h : Stable m k A)
    {O : Set (ℝ × ℝ)} {q α : ℂ} {r : ℝ} {w : (ℝ × ℝ) → ℝ × ℝ}
    (ho : Flat O) (hr : 0 < r) (hz : Shifts.disk (Complex.equivRealProdCLM q) r ⊆ O)
    (hv : TwoDisk.Supported (Shifts.disk (Complex.equivRealProdCLM q) r) w)
    (hu : TwoDisk.Core u.val q r a) (ha : a ≠ 0)
    (hU : u ∈ solenoidalFields) (hμ : physicalMean u = 0)
    (hs : TwoDisk.Steady w) (hd : TwoDisk.Separates w q)
    (hb : realize m (B u) ∈ A) (hw : realize m (u + wrap (hv.mono hz)) ∈ A) (hα : ‖α‖ = 1) :
    realize m (u + wrap ((hv.turn hr hα).mono hz)) ∈ A := by
  have he := realize_mem_lifted (A := A) hm
  exact (he _).mp (Planar.TorusCriterion.local_rotation_rule ho hr hz hv hu ha hU hμ hs hd
    (closed_lifted hc hm) (h.pull hm) ((he _).mpr hb) ((he _).mpr hw) hα)

end SingleControl.Stationary.Periodic
