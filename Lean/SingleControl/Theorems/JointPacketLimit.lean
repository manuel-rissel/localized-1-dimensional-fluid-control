module
public import SingleControl.Theorems.JointPacketMoment

/-! # One subsequence for every wall density and recovered packet test -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

variable {ι : Type} [Fintype ι] {L δ σ : ℝ} {A E Γ : Set Plane} {f : Frame L}
  {ξ : Plane → ℝ} {B M K A₀ θ r R : ℝ} {ψ : ι → ℝ → ℝ}
  {dom : Domain (interior A) Γ} {tube : Tube f A E δ}
  {c : Arcs (interior A) Γ} {y : ι → Cone.Rough.BoundaryData c}


theorem finite_wall_subsequence (w : ι → ℕ → Wall L) {C : ℝ}
    (hb : ∀ i n, ‖w i n‖ ≤ C) :
    ∃ (p : ℕ → ℕ), StrictMono p ∧ ∀ i, ∃ e : Wall L, ‖e‖ ≤ C ∧
      ∀ v : Wall L, Tendsto (fun n => ⟪w i (p n),v⟫_ℝ) atTop (𝓝 ⟪e,v⟫_ℝ) := by
  classical
  have aux (S : Finset ι) : ∃ (p : ℕ → ℕ), StrictMono p ∧
      ∀ i ∈ S, ∃ e : Wall L, ‖e‖ ≤ C ∧
        ∀ v : Wall L, Tendsto (fun n => ⟪w i (p n),v⟫_ℝ) atTop (𝓝 ⟪e,v⟫_ℝ) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,fun _ hi => by simp at hi⟩
    | @insert i S _ ih =>
      obtain ⟨p,hp,h⟩ := ih
      obtain ⟨e,q,hq,he,hw⟩ :=
        wall_weak_subsequence (fun n => w i (p n)) (Eventually.of_forall fun n => hb i (p n))
      refine ⟨p ∘ q,hp.comp hq,?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact ⟨e,he,hw⟩
      obtain ⟨e',he',hw'⟩ := h k hk
      exact ⟨e',he',fun v => (hw' v).comp hq.tendsto_atTop⟩
  obtain ⟨p,hp,h⟩ := aux Finset.univ
  exact ⟨p,hp,fun i => h i (Finset.mem_univ _)⟩

/-- A common mesh sequence, with the error density computed before choosing
any test or any of the varying temporal coefficients. -/
structure JointLimit (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (c : Arcs (interior A) Γ) (σ B M K A₀ θ r R : ℝ)
    (ψ : ι → ℝ → ℝ) (h : ℕ → ℝ) (z : ι → ℕ → Scalar (interior A)) where
  y : ι → Cone.Rough.BoundaryData c
  Ψ : ι → Wall L
  w : ι → ℕ → Wall L
  e : ι → Wall L
  mesh : Tendsto h atTop (𝓝[>] 0)
  inlet : ∀ i, ⇑(y i) =ᵐ[Cone.Inlet.ds c] ψ i
  profile : ∀ i, ⇑(Ψ i) =ᵐ[volume.restrict (Ico (0:ℝ) L)] fullTrace f σ (ψ i)
  packet : ∀ i n, Delivered f A E δ B M K A₀ θ r R (h n) (fullTrace f σ (ψ i)) (z i n) (w i n)
  bound : ∀ i, e i ∈ essentialBall L (correctionConstant A₀ M B K r R * θ)
  norm : ∀ i, ‖e i‖ ≤ correctionConstant A₀ M B K r R * θ * √L
  weak : ∀ i v, Tendsto (fun n => ⟪w i n,v⟫_ℝ) atTop (𝓝 ⟪e i,v⟫_ℝ)
  recovered : ∀ i v, Tendsto (fun n => normalized dom (z i n) (h n) v) atTop
    (𝓝 (functional dom (y i) v + wallLoad tube dom (e i) v))

variable {h : ℕ → ℝ} {z : ι → ℕ → Scalar (interior A)}

theorem joint_limit (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (align : AlignedFrame f c σ) (hψ : ∀ i, SingleControl.Inlet.Trace c (ψ i))
    (hB : 0 ≤ B) (hr : 0 < r) (hR : 0 < R) (hA : 0 < A₀) (hθ : 0 < θ)
    (ht : Tendsto h atTop (𝓝[>] 0))
    (hd : ∀ i n, ∃ w,
      Delivered f A E δ B M K A₀ θ r R (h n) (fullTrace f σ (ψ i)) (z i n) w) :
    ∃ p : ℕ → ℕ, StrictMono p ∧
      Nonempty (JointLimit tube dom c σ B M K A₀ θ r R ψ (h ∘ p) (fun i => z i ∘ p)) := by
  choose w hw using hd
  choose Ψ hΨ using fun i => (hw i 0).wall_profile
  obtain ⟨p,hp,he⟩ := finite_wall_subsequence w (fun i n => (hw i n).bound)
  choose e hb hweak using he
  have hy i := (Cone.Inlet.trace_Lp (hψ i)).coeFn_toLp
  have h := ht.comp hp.tendsto_atTop
  refine ⟨p,hp,⟨⟨_,Ψ,fun i => w i ∘ p,e,h,hy,hΨ,fun i n => hw i (p n),?_,hb,hweak,?_⟩⟩⟩
  · exact fun i => essentialBall_weak (w := w i ∘ p)
      (Eventually.of_forall fun n => (hw i (p n)).essential) (hweak i)
  exact fun i => normalized_limit tube dom align (hψ i) (hy i) hB hr hR hA hθ h
    (Eventually.of_forall fun n => hw i (p n)) (fun v => hweak i (readNormal tube dom v))

end SingleControl.Calibration
