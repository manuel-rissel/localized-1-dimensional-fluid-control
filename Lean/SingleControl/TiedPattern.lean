module
public import SingleControl.TiedSelected

/-! # The selected class in the arclength of its distinguished branch -/

@[expose] public noncomputable section
namespace SingleControl.Tied
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Rigidity SingleControl.Separate
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}

open SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Reversal
open SingleControl.SignedRealization (Law)
variable {I : Law p} {Z : H Ω} {ι : Type} [Fintype ι]

open SingleControl.Inlet
open SingleControl.SignedRealization (tied mem_tied copies Stable copySign)
variable {t v : ℝ} {B : Band p t} {i : Fibre p t}
  {L : Finset (SignedRealization.Probe I)}

namespace ClassWindow
variable (C : ClassWindow dom Z B i L v)

def key (dom : Domain Ω Γ) (B : Band p t) (L : Finset (SignedRealization.Probe I))
    (i : Fibre p t) (v : ℝ) : ↥(tied dom B L i v) := ⟨i,self_mem dom B L i v⟩

def e (j : ↥(tied dom B L i v)) := (C.response _ j.property).choose

def d (j : ↥(tied dom B L i v)) := (C.response _ j.property).choose_spec.choose

theorem signed (j : ↥(tied dom B L i v)) :
    B.SignedCopies i j.val I.φ (Separate.Y dom p) (SignedRealization.V dom p (I := I))
      C.l C.r (C.e j) (C.d j) :=
  (C.response _ j.property).choose_spec.choose_spec

theorem e_key : C.e (key dom B L i v) = 1 := by
  rw [← (C.signed _).sign v C.stable.center]
  exact (congrArg Real.sign (div_self (B.slope_ne i (C.stable.inside C.stable.center)))).trans
    Real.sign_one

theorem d_key : C.d (key dom B L i v) = 0 := by
  have h : B.a i v = C.e (key dom B L i v) * B.a i v + C.d (key dom B L i v) :=
    (C.signed (key dom B L i v)).offset v C.stable.center
  rw [C.e_key,one_mul] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

theorem at_inlet (j : ↥(tied dom B L i v)) (s : ℝ) (hs : s ∈ Ioo C.x C.y) :
    C.e j*s+C.d j ∈ Ioo 0 c.L := by
  obtain ⟨u,hu,rfl⟩ := C.sub hs
  rw [← (C.signed j).offset u hu]
  have hi := C.stable.inside hu
  exact positive_preimage p (B.positive.trans hi.1) (B.right _ hi j.val)

theorem separate (j k : ↥(tied dom B L i v)) (hj : j ≠ k)
    (s : ℝ) (hs : s ∈ Ioo C.x C.y) (t : ℝ) (ht : t ∈ Ioo C.x C.y) :
    C.e j*s+C.d j ≠ C.e k*t+C.d k := by
  obtain ⟨u,hu,rfl⟩ := C.sub hs
  obtain ⟨w,hw,rfl⟩ := C.sub ht
  rw [← (C.signed j).offset u hu,← (C.signed k).offset w hw]
  intro he
  have h := congrArg p.u he
  rw [B.right u (C.stable.inside hu),B.right w (C.stable.inside hw)] at h
  subst w
  exact hj (Subtype.ext (B.distinct _ (C.stable.inside hu) he))

def pattern : Pattern dom I ↥(tied dom B L i v) where
  base := key dom B L i v
  a := C.x
  b := C.y
  lt := C.small
  e := C.e
  d := C.d
  orient j := (C.signed j).orientation
  e_base := C.e_key
  d_base := C.d_key
  inside := C.at_inlet
  apart := C.separate
  f j s hs := by
    obtain ⟨u,hu,rfl⟩ := C.sub hs
    rw [← (C.signed j).offset u hu,B.right u (C.stable.inside hu),B.right u (C.stable.inside hu)]
  Y j s hs := by
    obtain ⟨u,hu,rfl⟩ := C.sub hs
    rw [← (C.signed j).offset u hu,(C.signed j).tangential u hu]
  trace j s hs := by
    obtain ⟨u,hu,rfl⟩ := C.sub hs
    rw [← (C.signed j).offset u hu,(C.signed j).trace u hu]
  probes j s hs k := by
    obtain ⟨u,hu,rfl⟩ := C.sub hs
    rw [← (C.signed j).offset u hu,(C.signed j).probes u hu k]

end ClassWindow
end SingleControl.Tied
