module
public import SingleControl.SignedBarrierWalk
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Vanishing wave and probe streams at both inlet endpoints -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.CollarWave SingleControl.Pulse.Cartesian
open WavePacket WavePacket.Word
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 600000

variable {Ω Γ E N : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {m : Cut.OutwardLift p Y}
  {r t ε δ h u d θ L R T A : ℝ} {f : Frame L} {U K H₀ I : Set ℝ}
  {B : Inlet.Band p t} {q : Window B U u} {F : Finset (Separate.Probe I)}
  {e : Persistent dom B F U} {a : Aligned f c θ} {b : CollarWave.Band f Ω E δ R}
  {W : List (Leg q.levels)} {x y : Plane}


open SingleControl.Separate
variable {V D : Set Plane} {s z : Switched.Stream}

structure Ends (c : Arcs Ω Γ) (V : Set Plane) : Prop where
  op : IsOpen V
  first : c.ξ 0 ∈ V
  last : c.ξ c.L ∈ V

theorem Ends.inter (hv : Ends c V) (hd : Ends c D) : Ends c (V ∩ D) :=
  ⟨hv.op.inter hd.op,⟨hv.first,hd.first⟩,⟨hv.last,hd.last⟩⟩

theorem ends_of_support (c : Arcs Ω Γ) (hc : IsCompact K) (hs : K ⊆ Ioo 0 c.L) :
    Ends c (c.ξ '' K)ᶜ := by
  refine ⟨(hc.image c.smooth.continuous).isClosed.isOpen_compl,?_,?_⟩
  · rintro ⟨y,hy,he⟩
    have h₀ := c.inj (Or.inl (Ioo_subset_Icc_self (hs hy))) (Or.inl (left_mem_Icc.mpr c.pos.le)) he
    exact (hs hy).1.ne h₀.symm
  rintro ⟨y,hy,he⟩
  have h₀ := c.inj (Or.inl (Ioo_subset_Icc_self (hs hy))) (Or.inl (right_mem_Icc.mpr c.pos.le)) he
  exact (hs hy).2.ne h₀

theorem level_ends (dom : Domain Ω Γ) (p : Densities c) (l : Level I)
    (hi : tsupport (l.signal p) ⊆ Ioo 0 c.L) :
    ∃ V, Ends c V ∧ ∀ x ∈ frontier Ω, x ∈ V → streams dom p l x = 0 := by
  have hh := level_weighted dom p l
  refine ⟨_,ends_of_support c (l.signal_compact p) hi,?_⟩
  intro x hx hn
  by_cases hs : x ∈ c.ξ '' Ioo 0 c.L
  · obtain ⟨y,hy,rfl⟩ := hs
    have he : y ∉ tsupport (l.signal p) := fun h => hn (mem_image_of_mem _ h)
    change (l.lift dom p).ψ _ = _
    rw [hh.2.1 _ hy,image_eq_zero_of_notMem_tsupport he,mul_zero]
  exact hh.2.2 x hx hs

theorem wall_gradient (w : WallMotion dom) (ho : IsOpen V)
    (hs : ∀ z ∈ frontier Ω, z ∈ V → s.ψ z = 0) (hx : x ∈ frontier Ω) (hv : x ∈ V) :
    fderiv ℝ s.ψ x (w.flow.Z x) = 0 := by
  have he : s.ψ ∘ w.path x =ᶠ[𝓝 0] (fun _ => (0:ℝ)) := by
    filter_upwards [(w.path_smooth x).continuous.continuousAt.eventually
      (ho.eventually_mem (by simpa using hv : w.path x 0 ∈ V))] with t ht
    exact hs _ (w.on_wall hx t) ht
  have hd := (s.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 (w.curve x 0)
  rw [w.path_zero] at hd
  exact hd.deriv.symm.trans (he.deriv_eq.trans (deriv_const _ _))

theorem wall_bracket (dom : Domain Ω Γ) (ho : IsOpen V)
    (hs : ∀ z ∈ frontier Ω, z ∈ V → s.ψ z = 0)
    (hz : ∀ x ∈ frontier Ω, x ∈ V → z.ψ x = 0)
    (hx : x ∈ frontier Ω) (hv : x ∈ V) : physicalPoisson s.ψ z.ψ x = 0 := by
  obtain ⟨w⟩ := WallMotion.exists_motion dom
  have hn : w.flow.Z x ≠ 0 := by
    intro he
    have h₀ := congrArg norm (w.vector_field hx)
    rw [he,Arc.turn_norm,w.normal hx] at h₀
    simp [vector] at h₀
  have h₁ := wall_gradient w ho (s := s) hs hx hv
  have h₂ := wall_gradient w ho (s := z) hz hx hv
  rw [Hamilton.linear] at h₁ h₂
  unfold physicalPoisson
  by_cases ht : (w.flow.Z x).1 = 0
  · have hu : (w.flow.Z x).2 ≠ 0 := fun h => hn (Prod.ext ht h)
    apply (mul_eq_zero.mp ?_).resolve_left hu
    linear_combination (fderiv ℝ s.ψ x (1,0)) * h₂ - (fderiv ℝ z.ψ x (1,0)) * h₁
  apply (mul_eq_zero.mp ?_).resolve_left ht
  linear_combination (fderiv ℝ z.ψ x (0,1)) * h₁ - (fderiv ℝ s.ψ x (0,1)) * h₂

end SingleControl.Signed
