module
public import SingleControl.MeshUnique

/-! # From compact response families to a continuous solution map -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d s e w η ε : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

theorem map_of_compacts {E W : Type} [MetricSpace E] [TopologicalSpace W]
    {R : E → W → Prop}
    (hu : ∀ x y z, R x y → R x z → y = z)
    (hc : ∀ S : Set E, IsCompact S → ∃ Z : C(S,W), ∀ x : S, R x.val (Z x)) :
    ∃ Z : C(E,W), ∀ x, R x (Z x) := by
  have he (x) : ∃ z, R x z := by
    obtain ⟨Z,hZ⟩ := hc {x} isCompact_singleton
    exact ⟨_,hZ ⟨x,mem_singleton _⟩⟩
  choose Z hZ using he
  refine ⟨⟨Z,?_⟩,hZ⟩
  apply SeqContinuous.continuous
  intro u x h
  let S := insert x (range u)
  obtain ⟨V,hV⟩ := hc S h.isCompact_insert_range
  let i (n) : S := ⟨u n,mem_insert_of_mem _ (mem_range_self n)⟩
  let y : S := ⟨x,mem_insert _ _⟩
  have hi : Tendsto i atTop (𝓝 y) := tendsto_subtype_rng.mpr h
  have hv : V = (⟨fun z : S => Z z.val,by
      exact V.continuous.congr fun z => hu _ _ _ (hV z) (hZ z.val)⟩ : C(S,W)) := by
    ext z
    exact hu _ _ _ (hV z) (hZ z.val)
  have ht := (V.continuous.tendsto y).comp hi
  rw [hv] at ht
  exact ht

end SingleControl.Mesh
