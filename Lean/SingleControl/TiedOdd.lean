module
public import SingleControl.TiedReflect
public import SingleControl.TiedCurvature
public import SingleControl.MirrorWall

/-! # Propagation of the odd inlet trace from a single reflected subarc -/

@[expose] public noncomputable section
namespace SingleControl.Tied
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Rigidity SingleControl.Separate
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}

open SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Reversal
open SingleControl.SignedRealization (Law)
variable {I : Law p} {Z : H Ω} {ι : Type} [Fintype ι]

open SingleControl.Reflection
namespace Pattern

variable {A : Pattern dom I ι} {S : Mirror} {j : ι}

theorem odd_level (hS : Geometric S p 0) (hj : A.e j = -1)
    (he : ∀ s ∈ Ioo A.a A.b, S.act (c.ξ s) = c.ξ (A.e j*s+A.d j))
    (q : Level (Ioi 0)) :
    ∃ u : Switched.Stream, Weighted p (fun y => I.φ y * q.q (p.u y)) u ∧
      ∀ x ∈ closure Ω, u.ψ (S.act x) = -u.ψ x := by
  have ht : Inlet.Trace c (fun y => I.φ y * q.q (p.u y)) :=
    ⟨I.trace.smooth.mul (q.smooth.comp p.smooth_u),fun y hy => by rw [I.trace.off _ hy,zero_mul]⟩
  obtain ⟨u,hu⟩ := Signed.weighted_stream dom p ht
  obtain ⟨k,hk⟩ := SignedRealization.level_probe dom I q.smooth q.nonneg hu q.localizes
  refine ⟨u,hu,global_odd dom hS.maps hu.1 A.lt A.first
    (τ := fun s => A.e j*s+A.d j) (fun _ hs => A.inside j _ hs) he ?_ ?_⟩
  · intro s hs
    simp only [hu.2.1 _ (A.inside j _ hs),hu.2.1 _ (A.first hs),A.f j _ hs,A.trace j _ hs]
    simp only [hj,neg_mul,one_mul,mul_neg]
  intro s hs
  simpa only [hk,tangent_minus,hj,neg_one_mul] using A.probes j s hs k

theorem odd_inlet (hS : Geometric S p 0) (hj : A.e j = -1)
    (he : ∀ s ∈ Ioo A.a A.b, S.act (c.ξ s) = c.ξ (A.e j*s+A.d j))
    (x : ℝ) (hx : x ∈ Ioo 0 c.L) : I.φ (c.L-x) = -I.φ x := by
  have hy : c.L-x ∈ Ioo 0 c.L := ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
  have hf := (hS.parity (show Inlet.Trace c 0 from ⟨contDiff_const,fun _ _ => rfl⟩)).1 x
  obtain ⟨_,hξ,_⟩ := hS.arclength x (.inl hx)
  rw [flip_in hx] at hξ
  obtain ⟨q,hq,_⟩ := Level.prescribe (isOpen_Ioi.mem_nhds (p.in_pos x hx)) 0
  obtain ⟨u,hu,ho⟩ := odd_level hS hj he q
  have h := ho (c.ξ x) (c.frontier_mem dom (Or.inl (Ioo_subset_Icc_self hx))).1
  simp only [← hξ,hu.2.1 _ hy,hu.2.1 _ hx,hf,hq,mul_one,← mul_neg] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 (p.in_pos _ hx).ne') h

/-- The odd extension to the outlet is automatic since the profile
vanishes off the inlet. -/
theorem reflected (hS : Geometric S p 0) (hj : A.e j = -1)
    (he : ∀ s ∈ Ioo A.a A.b, S.act (c.ξ s) = c.ξ (A.e j*s+A.d j)) :
    Geometric S p I.φ := by
  refine ⟨hS.maps,?_⟩
  intro x hx
  obtain ⟨hy,hξ,hf,_⟩ := hS.arclength x hx
  refine ⟨_,hy,hξ,hf,?_⟩
  rcases hx with hx|hx
  · rw [flip_in hx,odd_inlet hS hj he x hx]
  rw [flip_out hx,I.trace.off x (fun h => (h.2.trans c.gap).not_ge hx.1.le),
    I.trace.off _ (fun h => (h.2.trans c.gap).not_ge (le_sub_iff_add_le.mpr
      (add_le_add_right hx.2.le c.d))),neg_zero]

theorem contradiction [Nontrivial ι] (hp : A.Prepared Z) (hz : ProfileLift p Z)
    (hr : (hp.family hz).RigidConclusion) (hn : NoReflection p I.φ) : False := by
  obtain ⟨_,S,hS,h⟩ := hr
  obtain ⟨j,hj⟩ := exists_ne A.base
  have h' : A.e j = -1 ∧ ∀ s ∈ Ioo A.a A.b, S.act (c.ξ s) = c.ξ (A.e j*s+A.d j) := h j hj
  exact noReflection_iff.mp hn ⟨S,(reflected hS h'.1 h'.2).symmetric⟩

end Pattern
end SingleControl.Tied
