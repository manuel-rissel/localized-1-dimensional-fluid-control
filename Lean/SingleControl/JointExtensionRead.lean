module
public import SingleControl.JointExtensionWeak

/-! # Compactness criterion for final vorticity with a common free interval -/

@[expose] public noncomputable section
namespace SingleControl.Reflection.Joint
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open SingleControl.Pulse.Cartesian SingleControl.Calibration
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ : ℝ → ℝ}
    {K T M R : ℝ} {l : VelocityInterpolation Ω K}


variable {s : ℝ} {x : Solenoidal Ω} {f : Reset.Drive Ω T} {α : ℝ → ℝ}
    {g : Signals c T} {q : Scalar Ω}

theorem read_path {B : V Ω T →L[ℝ] Load Ω T} {a : Lp ℝ 2 (time T)}
    (hc : Channel Y α a B M) (hr : Reads dom Y x f α g q) (hi : Idle s α g)
    (hs : 0 ≤ s) (l : VelocityInterpolation Ω K) :
    ∃ u U, Path l 1 x.val u (Cone.Rough.wallLoad dom 1 f g + B u) U ∧
      FinalBalance l s f u U ∧ Mesh.vorticity Ω U T = q := by
  refine hc.physical.elim ?_
  intro J hv
  obtain ⟨hm,ht⟩ := hv
  obtain ⟨_,_,u,U,hu,he⟩ := hr
  have hp : Path l 1 x.val u (Cone.Rough.wallLoad dom 1 f g + B u) U :=
    (JointWall.switch hu l).path hm ht
  have hf := Mesh.load_late (g := g) dom hs f hm ht (hi.mono fun _ h => h.1) (hi.mono fun _ h => h.2) u
  exact ⟨u,U,hp,path_final hp hs hf,Mesh.vorticity_recovered (U := U) (s := T) dom he⟩

variable {x' : ℕ → Solenoidal Ω} {f' : ℕ → Reset.Drive Ω T} {α' : ℕ → ℝ → ℝ}
    {g' : ℕ → Signals c T} {q' : ℕ → Scalar Ω}
    {a : Lp ℝ 2 (time T)} {a' : ℕ → Lp ℝ 2 (time T)}

theorem read_limit (hY : ProfileLift p Y)
    (hs : 0 < s) (ht : s < T) (hx : Tendsto x' atTop (𝓝 x))
    (hf : Tendsto f' atTop (𝓝 f)) (ha : ⇑a =ᵐ[time T] α) (ha' : ∀ n, ⇑(a' n) =ᵐ[time T] α' n)
    (hα : Continuous α) (hα' : ∀ n, Continuous (α' n))
    (had : Tendsto a' atTop (𝓝 a)) (hM : 0 ≤ M)
    (h₀ : ∀ t ∈ Icc 0 T, ‖α t‖ ≤ M) (h₁ : ∀ n, ∀ t ∈ Icc 0 T, ‖α' n t‖ ≤ M)
    (h₂ : ∀ n, ‖Cone.Rough.wallLoad dom 1 (f' n) (g' n)‖ ≤ R)
    (h₃ : LoadLimit (fun n => Cone.Rough.wallLoad dom 1 (f' n) (g' n))
      (Cone.Rough.wallLoad dom 1 f g))
    (hr : Reads dom Y x f α g q) (hr' : ∀ n, Reads dom Y (x' n) (f' n) (α' n) (g' n) (q' n))
    (hi : Idle s α g) (hi' : ∀ n, Idle s (α' n) (g' n)) :
    Tendsto q' atTop (𝓝 q) := by
  obtain ⟨C,hC,h⟩ := profile_bound hY dom
  obtain ⟨B,hB⟩ := channel_exists dom hC hM h hα ha h₀
  choose B' hB' using fun n => channel_exists dom hC hM h (hα' n) (ha' n) (h₁ n)
  obtain ⟨N,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨u,U,hu,hz,hq⟩ := read_path hB hr hi hs.le l
  choose v V hv hZ hQ using fun n => read_path (hB' n) (hr' n) (hi' n) hs.le l
  have hx' : Tendsto (fun n => (x' n).val) atTop (𝓝 x.val) :=
    (continuous_subtype_val.tendsto x).comp hx
  obtain ⟨S,hS⟩ := hx'.norm.bddAbove_range
  have hd := fun n => (hB' n).distance hB h
  have hn := terminal dom hs ht x.property hx' (by positivity : 0 ≤ M * C * ‖curl Ω‖)
    (fun n => (hS (mem_range_self n)).trans (le_max_left S R)) (fun n => (h₂ n).trans (le_max_right S R))
    (fun n => (hB' n).bound) hB.bound hd (channel_zero had C) h₃ hv hu hf hZ hz
  rw [hq] at hn
  exact hn.congr hQ


end SingleControl.Reflection.Joint
