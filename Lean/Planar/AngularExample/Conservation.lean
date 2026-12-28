module

public import Planar.AngularExample.Integral

/-! # Circulation and angular momentum along any Euler return -/

@[expose] public noncomputable section
namespace Planar.Interior.AngularExample
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage
variable {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s t a b S ε δ : ℝ}
  {v u z w : X Ω} {D V W : Data Ω} {E : Submodule ℝ (X Ω)}

open WallEvolution
local notation "μ" => volume.restrict Ω
variable {o : Plane} {R c r : ℝ} {p : Four}

theorem change_bound (hc : ∀ x ∈ frontier Ω, p.eval x = c) (hs : s ∈ Icc 0 S)
    (hy : Driven dom Y D S) (hp : Approx dom Y s S P ε) :
    ‖test dom p (P.q S).1 - test dom p (P.q s).1‖ ≤ ‖test dom p‖ * ε * ‖S-s‖ := by
  let F (t : ℝ) := test dom p (P.q t).1
  let d (t : ℝ) := test dom p (P.r t)
  have hd (t) (_ : t ∈ Icc s S) : HasDerivWithinAt F (d t) (Icc s S) t :=
    ((test dom p).hasFDerivAt.comp_hasDerivAt t (P.deriv t)).hasDerivWithinAt
  have he (t) (ht : t ∈ Icc s S) : ‖d t‖ ≤ ‖test dom p‖ * ε := by
    have hv := (hy.euler t ⟨hs.1.trans ht.1,ht.2⟩).1
    have h := test_linearized hc hv (hp t ht).1
    have ha := ((test dom p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hp t ht).2.le (norm_nonneg _))
    rw [defect,zero_smul,zero_sub,map_sub,map_neg,h,neg_zero,zero_sub,norm_neg] at ha
    exact ha
  exact (convex_Icc s S).norm_image_sub_le_of_norm_hasDerivWithin_le hd he
    (left_mem_Icc.mpr hs.2) (right_mem_Icc.mpr hs.2)

theorem conserved (hc : ∀ x ∈ frontier Ω, p.eval x = c) (hs : s ∈ Icc 0 S)
    (hy : Driven dom Y D S) (hr : Response dom Y s S v z) :
    test dom p (curl Ω z) = test dom p (curl Ω v) := by
  obtain ⟨P,hP,hi,he⟩ := seq_response hr
  have hl := ((test dom p).continuous.continuousAt.tendsto.comp he).sub
    ((test dom p).continuous.continuousAt.tendsto.comp hi)
  have hn := (radius_limit.const_mul ‖test dom p‖).mul_const ‖S-s‖
  rw [mul_zero,zero_mul] at hn
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' hl.norm hn
    (fun n => change_bound hc hs hy (hP n))))

def observe (dom : Domain Ω Γ) (p : Four) : X Ω →L[ℝ] ℝ := (test dom p).comp (curl Ω)

theorem conserved_rule (hc : ∀ x ∈ frontier Ω, p.eval x = c)
    {x y f : X Ω} {U : X Ω →L[ℝ] X Ω} (h : rule dom x y f U) (v : X Ω) :
    observe dom p (U v) = observe dom p v := by
  obtain ⟨_,_,_,_,hy,_,hs,rfl,rfl,rfl,rfl⟩ := h
  exact conserved hc hs hy (response hy.rich hs v)

theorem kernel_stable (dom : Domain Ω Γ) (hc : ∀ x ∈ frontier Ω, p.eval x = c) :
    Returns.Stable (rule dom) (observe dom p).ker := by
  intro x y f U h _ _ _ v hv
  exact (conserved_rule hc h v).trans hv

theorem generated_zero (hc : ∀ x ∈ frontier Ω, p.eval x = c)
    (hw : observe dom p w = 0) : generated dom {w} ≤ (observe dom p).ker :=
  Returns.minimal (observe dom p).isClosed_ker (singleton_subset_iff.mpr hw) (kernel_stable dom hc)

def mass : Four := ⟨1,0,0,0⟩

def inertia (o : Plane) : Four := ⟨Profile.sq o,-2*o.1,-2*o.2,1⟩

theorem mass_eq (x : Plane) : mass.eval x = 1 := by simp [mass,Four.eval]

theorem inertia_eq (o x : Plane) : (inertia o).eval x = Profile.sq (x-o) := by
  simp [inertia,Four.eval,Profile.sq]
  ring

theorem mass_identity (dom : Domain Ω Γ) (w : X Ω) :
    observe dom mass w = circulation w := by simp [observe,test_eq,mass_eq,circulation]

theorem inertia_identity (dom : Domain Ω Γ) (o : Plane) (w : X Ω) :
    observe dom (inertia o) w = moment o w := by simp [observe,test_eq,inertia_eq,moment]

theorem mass_conserved {x y f : X Ω} {U : X Ω →L[ℝ] X Ω} (h : rule dom x y f U) (v : X Ω) :
    circulation (U v) = circulation v := by
  simp_rw [← mass_identity dom]
  exact conserved_rule (fun x _ => mass_eq x) h v

theorem angular_wall (ho : Ω = Shifts.disk o R) (x : Plane) (hx : x ∈ frontier Ω) :
    (inertia o).eval x = R^2 := (inertia_eq o x).trans (DiskControl.wall_radius ho hx)

theorem angular_conserved (ho : Ω = Shifts.disk o R)
    {x y f : X Ω} {U : X Ω →L[ℝ] X Ω} (h : rule dom x y f U) (v : X Ω) :
    moment o (U v) = moment o v := by
  simp_rw [← inertia_identity dom]
  exact conserved_rule (angular_wall ho) h v

end Planar.Interior.AngularExample
