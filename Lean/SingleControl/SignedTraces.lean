module
public import SingleControl.SignedPositiveMove
public import SingleControl.SeparatePhysical
public import SingleControl.SeparatePackets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite sums of trace directions and of their lifted fields -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}


variable {q q' : ℝ → ℝ} {g f : Switched.Stream}

/-- Algebraic closure under finite sums. Membership only provides an
expansion into signed probes, with no claim of joint availability. -/
def traces (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) : AddSubmonoid (ℝ → ℝ) :=
  AddSubmonoid.closure {q | Inlet.Trace c q ∧ Available dom c Y p.u q}

theorem mem_traces (h : Available dom c Y p.u q) (ht : Inlet.Trace c q) :
    q ∈ traces dom p Y :=
  AddSubmonoid.subset_closure ⟨ht,h⟩

def seeds (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) : Fields :=
  {Z | ∃ ψ : Plane → ℝ, ∃ B : Extension.Flow (closure Ω) ψ, B.Z ∈ probes dom p Y ∧ Z = B.Z}

theorem weighted_stream (dom : Domain Ω Γ) (p : Densities c) (h : Inlet.Trace c q) :
    ∃ g : Switched.Stream, Weighted p q g := by
  have hs : Inlet.Trace c (fun y => p.u y ^ 2 * q y) :=
    ⟨(p.smooth_u.pow 2).mul h.smooth,fun y hy => by rw [h.off y hy,mul_zero]⟩
  obtain ⟨g,hg,hb,ho⟩ := Separate.extend_inlet dom hs
  exact ⟨g,hg,hb,ho⟩

theorem weighted_zero (p : Densities c) : Weighted p 0 ⟨0,contDiff_const⟩ := by
  refine ⟨?_,by simp,by simp⟩
  intro x _
  change planarLap 0 x = 0
  simp [planarLap]

theorem weighted_add (hf : Weighted p q f) (hg : Weighted p q' g) :
    Weighted p (q+q') ⟨f.ψ + g.ψ,f.smooth.add g.smooth⟩ := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    change planarLap (f.ψ+g.ψ) x = 0
    have hn : planarLap (-g.ψ) x = 0 := by
      simpa [neg_one_smul,show planarLap g.ψ x = 0 from hg.1 x hx] using lap_scale (-1) g.smooth x
    rw [← sub_neg_eq_add,lap_difference (q := -g.ψ) f.smooth g.smooth.neg,
      show planarLap f.ψ x = 0 from hf.1 x hx,hn,sub_zero]
  · intro y hy
    simp only [Pi.add_apply,hf.2.1 y hy,hg.2.1 y hy,mul_add]
  intro x hx hn
  simp only [Pi.add_apply,hf.2.2 x hx hn,hg.2.2 x hx hn,add_zero]

theorem field_add (f g : Switched.Stream) :
    Extension.field (f.ψ + g.ψ) = Extension.field f.ψ + Extension.field g.ψ := by
  funext x
  have h := ((f.smooth.differentiable (by simp) x).hasFDerivAt.add
    (g.smooth.differentiable (by simp) x).hasFDerivAt).fderiv
  ext <;> simp [Extension.field,h,add_comm]

theorem field_unique (dom : Domain Ω Γ) (hf : Weighted p q f) (hg : Weighted p q g) :
    EqOn (Extension.field f.ψ) (Extension.field g.ψ) (closure Ω) := by
  have hb (x) (hx : x ∈ frontier Ω) : (f.ψ - g.ψ) x = 0 := by
    by_cases h : x ∈ c.ξ '' Ioo 0 c.L
    · obtain ⟨y,hy,rfl⟩ := h
      simp [hf.2.1 y hy,hg.2.1 y hy]
    simp [hf.2.2 x hx h,hg.2.2 x hx h]
  have hh (x) (hx : x ∈ Ω) : planarLap (f.ψ-g.ψ) x = 0 := by
    rw [lap_difference f.smooth g.smooth,show planarLap f.ψ x = 0 from hf.1 x hx,
      show planarLap g.ψ x = 0 from hg.1 x hx,sub_zero]
  intro x hx
  have he := zero_field (ψ := f.ψ - g.ψ) dom (f.smooth.sub g.smooth) hb hh hx
  have h := ((f.smooth.differentiable (by simp) x).hasFDerivAt.sub
    (g.smooth.differentiable (by simp) x).hasFDerivAt).fderiv
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [Extension.field,h,sub_apply,Pi.zero_apply,Prod.fst_zero,Prod.snd_zero] at h₁ h₂
  ext <;> simp [Extension.field] <;> linarith only [h₁,h₂]

/-- The harmonic lift of a sum is a sum of actual signed probe fields
on the closed physical domain. The global extensions may differ. -/
theorem expansion (hq : q ∈ traces dom p Y) :
    ∃ g : Switched.Stream, Weighted p q g ∧
      ∃ Z ∈ AddSubmonoid.closure (seeds dom p Y),
        EqOn Z (Extension.field g.ψ) (closure Ω) := by
  induction hq using AddSubmonoid.closure_induction with
  | mem q h =>
    obtain ⟨g,hg⟩ := weighted_stream dom p h.1
    let B := g.extend dom.bounded.closure
    have hB : B.Z ∈ probes dom p Y := ⟨q,h.2,h.1,g,hg,fun x hx => B.agree x hx⟩
    exact ⟨g,hg,B.Z,AddSubmonoid.subset_closure ⟨_,B,hB,rfl⟩,fun x hx => B.agree x hx⟩
  | zero =>
    refine ⟨_,weighted_zero p,0,AddSubmonoid.zero_mem _,?_⟩
    intro x _
    ext <;> simp [Extension.field]
  | add f g _ _ hf hg =>
    obtain ⟨s,hs,X,hX,hx⟩ := hf
    obtain ⟨r,hr,Z,hZ,hz⟩ := hg
    refine ⟨_,weighted_add hs hr,X+Z,AddSubmonoid.add_mem _ hX hZ,?_⟩
    change EqOn _ (Extension.field (s.ψ+r.ψ)) _
    rw [field_add s r]
    intro x h
    rw [Pi.add_apply,Pi.add_apply,hx h,hz h]

theorem expand_weighted (hq : q ∈ traces dom p Y) (hg : Weighted p q g) :
    ∃ Z ∈ AddSubmonoid.closure (seeds dom p Y), EqOn Z (Extension.field g.ψ) (closure Ω) := by
  obtain ⟨f,hf,Z,hZ,h⟩ := expansion hq
  exact ⟨Z,hZ,h.trans (field_unique dom hf hg)⟩

end SingleControl.Signed
