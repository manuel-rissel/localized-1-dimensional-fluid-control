module

public import Planar.InteriorProof.SeedDisks

/-!
# Translation centres in physical coordinates

The complex plane in the rotation argument is centred at the largest
vortex. Moving back to physical coordinates preserves the Euclidean
distances and the separation from the original small vortex.
-/

@[expose] public noncomputable section
namespace Planar.Interior.Shifts
open Set Metric LocalizedBoundary LocalizedBoundary.Spatial

variable {Ω : Set Plane} {E : Submodule ℝ (X Ω)} {a : ℝ} {z : Plane}

def center (z : Plane) (d : ℂ) := z + Complex.equivRealProdCLM d

def copies (z : Plane) (a : ℝ) (C : Plane → X Ω) (F : ℂ → ℂ) :=
  C (center z (F (Centres.p a)))

theorem center_p (z : Plane) (a : ℝ) : center z (Centres.p a) = z + Profile.p a := rfl

theorem dist_center (z x : Plane) (d : ℂ) :
    dist (Complex.equivRealProdCLM.symm x) (Complex.equivRealProdCLM.symm (center z d)) =
      ‖Complex.equivRealProdCLM.symm (x-z) - d‖ := by
  rw [dist_eq_norm,center,map_add,ContinuousLinearEquiv.symm_apply_apply,map_sub,
    sub_add_eq_sub_sub]

theorem centers (ha : 0 < a) (hΩ : disk z (3*a) ⊆ Ω)
    {A M : X Ω} {U : ℂ → X Ω} {C : Plane → X Ω}
    (hW : A + M + C (z + Profile.p a) ∈ E)
    (hU : ∀ u : ℂ, ‖u‖ = 1 → A + U u ∈ E)
    (hrule : Rotations.RotationRule E (Centres.permitted a) (Centres.p a) (a/160)
      (fun d => U (d / a) - M) (copies z a C)) :
    ∃ y : Plane, disk y (4*(a/160)) ⊆ Ω ∧
      (∀ x ∈ disk y (4*(a/160)), (a/160)^2 < Profile.sq (x-(z+Profile.p a))) ∧
      ∀ x ∈ disk y (3*(a/160)), C x - C (z+Profile.p a) ∈ E := by
  obtain ⟨q,_,hq,hc⟩ := Centres.explicit_translation (copy := copies z a C) ha hW hU hrule
  refine ⟨center z q,?_,?_,?_⟩
  · intro x hx
    rw [mem_disk (by positivity),dist_center] at hx
    apply hΩ
    rw [mem_disk (by positivity),dist_eq_norm,← map_sub]
    exact (hq _ hx).1.trans (by linarith)
  · intro x hx
    rw [mem_disk (by positivity),dist_center] at hx
    rw [sq_dist,← center_p,dist_center]
    exact (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mpr (hq _ hx).2
  · intro x hx
    rw [mem_disk (by positivity),dist_center] at hx
    have he := hc _ hx
    simp only [copies,id_eq,add_sub_cancel,center_p] at he
    rw [center,ContinuousLinearEquiv.apply_symm_apply,add_sub_cancel] at he
    exact he

theorem seed_inside {k : Plane → ℝ} (ha : 0 < a) (hΩ : disk z (3*a) ⊆ Ω)
    (hk : ∀ x ∈ tsupport k, Profile.sq x ≤ (a/1000)^2) :
    tsupport (move k (z+Profile.p a)) ⊆ Ω := by
  intro x hx
  have hr := move_radius (by positivity : 0 < a/1000) hk hx
  let e := Complex.equivRealProdCLM.symm
  have he : dist (e (z + Profile.p a)) (e z) = a := by
    rw [dist_comm,← center_p]
    unfold e
    rw [dist_center,sub_self,map_zero,zero_sub,norm_neg,Centres.radius ha]
  apply hΩ
  rw [mem_disk (by positivity)]
  apply (dist_triangle (e x) (e (z+Profile.p a)) (e z)).trans_lt
  rw [he]
  exact (add_le_add_left hr a).trans_lt (by linarith)

end Planar.Interior.Shifts
