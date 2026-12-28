module
public import SingleControl.Theorems.LocalSpaces
public import SingleControl.DiskBounded
public import SingleControl.EnergyControl
public import SingleControl.InteriorBridgeMatching

/-! # From a locally saturating family to exact observations in a bounded domain -/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior WallEvolution TwoDisk
open scoped Topology ContDiff

variable {Ω Γ O : Set Plane} {ι : Type} [Fintype ι] {w : ι → X Ω}
    {m n : ℂ} {b R L κ η : ℝ} {A M C : Plane → Plane}

/-- The bounded-domain conclusion in Theorem 4.2. Any of the four spaces
may satisfy the local hypothesis. -/
theorem bounded_family (dom : Domain Ω Γ) (hw : FixedWall.Profiles w)
    (hs : Energy.Saturating dom (range w))
    {ν T τ ε : ℝ} (hν : 0 < ν) (hτ : 0 ≤ τ) (hT : τ < T) (hε : 0 < ε)
    {x : H Ω} (hx : x ∈ Solenoidal Ω) {F : ℝ → H Ω}
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) (v : X Ω) {U : Set (X Ω)}
    (hU : U ∈ 𝓝 v) {k : ℕ} (G : X Ω → EuclideanSpace ℝ (Fin k))
    (hG : ContDiffOn ℝ 1 G U) (hsur : Function.Surjective (fderiv ℝ G v)) :
    ∃ y ∈ Interior.Reach ν τ T x F w, y ∈ U ∧ ‖y-v‖ < ε ∧ G y = G v :=
  InteriorBridge.nonlinear_near (Energy.dense_reach dom hw hs hν hτ hT hx hF)
    hU hG hsur hε

def InteriorMatching (Ω : Set Plane) (W : H Ω) : Prop :=
  ∀ ν T τ ε : ℝ, 0 < ν → 0 ≤ τ → τ < T → 0 < ε →
    ∀ x ∈ Solenoidal Ω, ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Ioo 0 T)) →
    ∀ (v : X Ω) (U : Set (X Ω)), U ∈ 𝓝 v → ∀ k : ℕ,
    ∀ G : X Ω → EuclideanSpace ℝ (Fin k), ContDiffOn ℝ 1 G U →
      Function.Surjective (fderiv ℝ G v) →
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo τ T ∧
      ∃ y : X Ω, Interior.Solves Ω ν T x (fun t => F t + α t • W) y ∧
        y ∈ U ∧ ‖y-v‖ < ε ∧ G y = G v

theorem interior_of_saturation (dom : Domain Ω Γ) {v₀ : X Ω}
    (hw : FixedWall.Profiles (fun _ : Unit => v₀)) (hs : LocallySaturating dom {v₀}) :
    InteriorMatching Ω (val Ω v₀) := by
  have he : Energy.Saturating dom (range fun _ : Unit => v₀) := by
    rw [range_const]
    exact ⟨.constant,.inr ((Energy.constant_local dom _).mpr hs)⟩
  intro ν T τ ε hν hτ hT hε x hx F hF v U hU k G hG hsur
  obtain ⟨y,⟨a,ha,hy⟩,hmem,he',hg⟩ := bounded_family dom hw he hν hτ hT hε hx hF v hU G hG hsur
  have hdrive : Multiple.drive F (fun _ : Unit => v₀) a = fun t => F t + a () t • val Ω v₀ := by
    funext t
    simp [Multiple.drive]
  rw [hdrive] at hy
  exact ⟨a (), (ha ()).1,(ha ()).2.1,(ha ()).2.2,y,hy,hmem,he',hg⟩
open Dependency in
theorem supported_profile {v : Plane → Plane} {q : X Ω} (hi : O ⊆ Ω) (hu : Supported O v)
    (he : ⇑(val Ω q) =ᵐ[volume.restrict Ω] vectorEquiv ∘ v) :
    FixedWall.Profiles (fun _ : Unit => q) := by
  have ht' : tsupport (vectorEquiv ∘ v) ⊆ tsupport v := by
    apply closure_mono
    exact fun _ hx hzero => hx (by rw [Function.comp_apply,hzero,map_zero])
  have hc := hu.compact.of_isClosed_subset (isClosed_tsupport _) ht'
  have hsm := vectorEquiv.contDiff.comp hu.smooth
  have hd : ∀ x, divergence (vectorEquiv ∘ v) x = 0 := by
    intro x
    rw [divergence,Fin.sum_univ_two,(TwoDisk.derivatives hu.smooth x).1,
      (TwoDisk.derivatives hu.smooth x).2]
    exact hu.sol x
  exact fun _ => ⟨_,hsm,hc,ht'.trans (hu.inside.trans hi),hd,he⟩

/-- Theorem 5.3 on a bounded domain. The selected field is fixed before
the PDE data. The local return assertion refers to constant forcing in H¹. -/
theorem theorem_5_3_i (dom : Domain Ω Γ) (hi : O ⊆ Ω)
    (h : Disk.ClosedArrangement O m n b R L κ η A M C) :
    ∃ q : X Ω, ⇑(val Ω q) =ᵐ[volume.restrict Ω] vectorEquiv ∘ (A+M+C) ∧
      LocallySaturating dom {q} ∧ InteriorMatching Ω (val Ω q) := by
  obtain ⟨q,he,hs,_⟩ := Disk.theorem_5_3_i dom hi h
  exact ⟨q,he,hs,interior_of_saturation dom (supported_profile hi h.whole he) hs⟩

theorem remark_5_4_i (dom : Domain Ω Γ) (hi : O ⊆ Ω)
    (h : Disk.ClosedArrangement O m n b R L κ η A M C)
    {a d e : ℝ} (hw : a*d*e ≠ 0) :
    ∃ q : X Ω, ⇑(val Ω q) =ᵐ[volume.restrict Ω] vectorEquiv ∘ (a • A+d • M+e • C) ∧
      LocallySaturating dom {q} ∧ InteriorMatching Ω (val Ω q) :=
  theorem_5_3_i dom hi (h.scale hw)

end SingleControl.Theorems
