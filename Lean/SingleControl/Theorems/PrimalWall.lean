module

public import SingleControl.Theorems.PrimalWallReach
public import Planar.Profile

/-! # Theorem 2.1 by overlap stresses, primal rank transport and uniform returns -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.PrimalWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Interior
open scoped Topology ContDiff

/-- Identify the jet of the displayed physical profile and its generated
patch without invoking a previous controllability result. -/
theorem profile {Ω ω₀ : Set Plane} {z : Plane} {a : ℝ}
    (d : SmoothDomain Ω) (hsub : ω₀ ⊆ Ω)
    (ha : 0 < a) (hω : ClosedDisk z (3*a) ⊆ ω₀) :
    ∃ q : X Ω, val Ω q = field Ω ha z ∧
      Planar.Interior.FixedWall.Profiles (fun _ : Unit => q) ∧
      Energy.Local (Energy.identity Ω)
        (Energy.space d.wall (Energy.identity Ω) .constant (range fun _ : Unit => q)) := by
  have hi (x) (hx : Planar.Profile.sq (x-z) < (3*a)^2) : x ∈ ω₀ := hω hx.le
  obtain ⟨q,hq,_⟩ := Planar.Profile.jet d.wall hsub ha hi
  refine ⟨q,?_,fun _ => ⟨_,Planar.Profile.smooth ha z,Planar.Profile.compact ha z,
    (Planar.Profile.localized ha hi).trans hsub,Planar.Profile.solenoidal ha z,hq⟩,?_⟩
  · apply Lp.ext
    rw [← formula_eq ha] at hq
    unfold field ofTest
    exact hq.trans (MemLp.coeFn_toLp _).symm
  · apply generated_patch d.wall ha (fun x hx => hsub (hi x hx))
    rw [← unit_weights] at hq
    simpa only [weighted,one_smul] using hq

/-- Approximation and exact local observations by one scalar amplitude.
The three vortices are fixed before the experiment. -/
theorem theorem_2_1 {Ω ω₀ : Set Plane} {z : Plane} {a : ℝ} (d : SmoothDomain Ω) (hsub : ω₀ ⊆ Ω)
    (ha : 0 < a) (hω : ClosedDisk z (3*a) ⊆ ω₀)
    {ν T b ε : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (hbt : b < T) (hε : 0 < ε)
    {x : H Ω} (hx : Orthogonal Ω x) {F : ℝ → H Ω}
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    {k : ℕ} (G : X Ω → EuclideanSpace ℝ (Fin k)) (v : X Ω)
    {U : Set (X Ω)} (hU : U ∈ 𝓝 v) (hG : ContDiffOn ℝ 1 G U)
    (hs : Function.Surjective (fderiv ℝ G v)) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ y : X Ω, Solves Ω ν T x (fun t => F t + α t • field Ω ha z) y ∧
        y ∈ U ∧ ‖y - v‖ < ε ∧ G y = G v := by
  obtain ⟨q,hq,hw,hl⟩ := profile d hsub ha hω
  have hd := dense_reach d.wall hw hl hν hb hbt ((orthogonal_iff d x).mp hx) hf
  obtain ⟨y,⟨α,hα,hy⟩,hyU,he,hmatch⟩ :=
    InteriorBridge.nonlinear_near hd hU hG hs hε
  refine ⟨α (),(hα ()).1,(hα ()).2.1,(hα ()).2.2,y,?_,hyU,he,hmatch⟩
  have hdrive : Planar.Interior.Multiple.drive F (fun _ : Unit => q) α =
      fun t => F t + α () t • field Ω ha z := by
    funext t
    simp [Planar.Interior.Multiple.drive,hq]
  rwa [hdrive] at hy

end SingleControl.Theorems.PrimalWall
