module
public import SingleControl.AppendixWallDrift
public import SingleControl.AppendixWallTarget

/-! # Compact families of scalar backgrounds and independent normal amplitudes -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

open Planar.WallData (read read_ae joint_read)
variable {Ω E Γ : Set Plane} {T b : ℝ} {S : Type} [TopologicalSpace S]
  {a : S → ℝ → ℝ} {g : S → ℝ → Plane → ℝ}

/-- Compact parameter families require joint continuity of first derivatives
of G, with no uniform bounds on higher derivatives. We use smooth ambient
extensions and require vanishing only on the physical wall on the free tail. -/
structure Background (Ω : Set Plane) (b T : ℝ) (a : S → ℝ → ℝ) (g : S → ℝ → Plane → ℝ) : Prop where
  amplitude : Continuous (fun z : S × ℝ => a z.1 z.2)
  smooth : ∀ k, ContDiff ℝ ∞ (Function.uncurry (g k))
  value : Continuous (fun z : (S × ℝ) × Plane => g z.1.1 z.1.2 z.2)
  space : Continuous (fun z : (S × ℝ) × Plane => fderiv ℝ (g z.1.1 z.1.2) z.2)
  time : Continuous (fun z : (S × ℝ) × Plane =>
    fderiv ℝ (Function.uncurry (g z.1.1)) (z.1.2,z.2) (1,0))
  free : ∀ k t, t ∈ Icc b T → a k t = 0 ∧ ∀ x ∈ frontier Ω, g k t x = 0

namespace Background
variable (h : Background Ω b T a g) (dom : Domain Ω Γ)

def z (k : S) : Trace Ω := wall dom (h.smooth k)

theorem scalar : Continuous (fun x : S × ℝ => (h.z dom x.1).g x.2) :=
  joint_read dom (f := fun x : S × ℝ => g x.1 x.2) (fun x => (smooth_slice (h.smooth x.1) x.2).continuous) h.value

theorem slope : Continuous (fun x : S × ℝ => (h.z dom x.1).grad x.2) :=
  joint_read dom (f := fun x : S × ℝ => Spatial.gradient (g x.1 x.2))
    (fun x => (smooth_gradient (smooth_slice (h.smooth x.1) x.2)).continuous)
    (gradMap.continuous.comp h.space)

theorem derivative : Continuous (fun x : S × ℝ => (h.z dom x.1).dt x.2) := by
  let f := fun (x : S × ℝ) (y : Plane) =>
    fderiv ℝ (Function.uncurry (g x.1)) (x.2,y) (1,0)
  have hc (x : S × ℝ) : Continuous (f x) := h.time.comp (continuous_const.prodMk continuous_id)
  exact (Planar.FreeControl.sourceMap dom).continuous.comp (joint_read dom hc h.time)

theorem wall_zero (k : S) (t : ℝ) (ht : t ∈ Icc b T) (w : X Ω) :
    wallPair (h.z dom k) t w = 0 := by
  let H := smooth_slice (h.smooth k) t
  have hp := poisson_pair dom (Planar.WallData.smooth_zero dom H (h.free k t ht).2
    (read_ae dom H.continuous) (read_ae dom (smooth_gradient H).continuous)) w
  rw [real_inner_comm,real_inner_comm (curl Ω w)] at hp
  exact add_eq_zero_iff_eq_neg.mpr hp

theorem uniform [CompactSpace S] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k t, t ∈ Icc 0 T → |a k t| ≤ B ∧ ‖(h.z dom k).g t‖ ≤ B ∧
      SmoothLift ((h.z dom k).g t) ((h.z dom k).grad t) B := by
  have ht : IsCompact (univ ×ˢ Icc 0 T : Set (S × ℝ)) := isCompact_univ.prod isCompact_Icc
  have hs := ht.prod dom.bounded.isCompact_closure
  obtain ⟨A,hA⟩ := ht.exists_bound_of_continuousOn h.amplitude.continuousOn
  obtain ⟨U,hU⟩ := ht.exists_bound_of_continuousOn (h.scalar dom).continuousOn
  obtain ⟨V,hV⟩ := hs.exists_bound_of_continuousOn h.value.continuousOn
  obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn (gradMap.continuous.comp h.space).continuousOn
  let B := max 0 (max (max A U) (max V D))
  have hb : 0 ≤ B := le_max_left _ _
  refine ⟨B,hb,fun k t h₁ => ?_⟩
  have hx : (k,t) ∈ (univ ×ˢ Icc 0 T : Set (S × ℝ)) := ⟨mem_univ _,h₁⟩
  have h₂ : max A U ≤ B := le_max_of_le_right (le_max_left _ _)
  have h₃ : max V D ≤ B := le_max_of_le_right (le_max_right _ _)
  have h₄ := smooth_slice (h.smooth k) t
  have he : ⇑((h.z dom k).g t) =ᵐ[volume.restrict Ω] g k t := read_ae dom h₄.continuous
  have he' : ⇑((h.z dom k).grad t) =ᵐ[volume.restrict Ω] Spatial.gradient (g k t) :=
    read_ae dom (smooth_gradient h₄).continuous
  refine ⟨(hA _ hx).trans ((le_max_left _ _).trans h₂),
    (hU _ hx).trans ((le_max_right _ _).trans h₂),hb,?_,?_,_,h₄,he,he'⟩
  · filter_upwards [he,ae_restrict_mem dom.isOpen.measurableSet] with y hy hy'
    rw [hy]
    exact (hV ((k,t),y) ⟨hx,subset_closure hy'⟩).trans ((le_max_left _ _).trans h₃)
  · filter_upwards [he',ae_restrict_mem dom.isOpen.measurableSet] with y hy hy'
    rw [hy]
    exact (hD ((k,t),y) ⟨hx,subset_closure hy'⟩).trans ((le_max_right _ _).trans h₃)

end Background
end SingleControl.AppendixWall
