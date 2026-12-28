module
public import SingleControl.Theorems.Cylinder

/-! # Uniform boundary approximation on compact sets of space-time forces -/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open scoped Topology ContDiff InnerProductSpace
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω}

variable {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ}

/-- The same coefficient works for the initial ball and every representative
of every force in the compact set. The pressure is for that solution. -/
theorem Uniform.cylinder (h : Uniform p φ) (dom : Domain Ω Γ)
    {b ε ζ R : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T) (hε : 0 < ε)
    (hζ : 0 < ζ) (hR : 0 < R)
    {V : Set (X Ω)} (hV : IsCompact V)
    {B : Set (ForceFubini.Joint Ω T)} (hB : IsCompact B) :
    ∃ α : V → ℝ → ℝ, Wall.Family V T b ζ α ∧ ∃ γ < ε,
      ∀ x ∈ Solenoidal Ω, ‖x‖ ≤ R → ∀ f ∈ B, ∀ F : ℝ → H Ω,
        ForceFubini.Represents f F T → ∀ v : V,
        ∃ (y : X Ω) (u : Wall.Motion p φ ν T F (α v)),
          u.U 0 = x ∧ u.U T = val Ω y ∧ ‖y-v.val‖ ≤ γ ∧
          ∃ P, Pressure.MomentumWithPressure ν T u.U u.vortGradient F P := by
  let W := insert (0 : X Ω) V
  let j : C(V,W) := ⟨fun v => ⟨v.val,mem_insert_of_mem _ v.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  have hs := h ν T b ε ζ hν hb ht hε hζ R hR W (insert_nonempty _ _) (hV.insert _)
  unfold Reset.Drive at hs
  rw [← restrict_Ioo_eq_restrict_Icc] at hs
  let E := ForceFubini.equiv Ω T
  obtain ⟨α,hα,γ,hγ,hg⟩ := hs (insert 0 (E '' B)) (insert_nonempty _ _)
    ((hB.image E.continuous).insert _)
  refine ⟨fun v => α (j v),hα.comp j,γ,hγ,fun x hx hr f hf F he v => ?_⟩
  have heq : ⇑(E f) =ᵐ[volume.restrict (Ioo 0 T)] F := by
    have hk : ForceFubini.Represents f (E f) T := ForceFubini.equiv_sample f
    unfold ForceFubini.Represents at hk he
    filter_upwards [hk,he] with t h₁ h₂
    exact Lp.ext (h₁.trans h₂.symm)
  obtain ⟨y,⟨u,hu,hT⟩,hy⟩ := hg x hx hr (E f) (mem_insert_of_mem _ (mem_image_of_mem E hf))
    F heq (j v)
  exact ⟨y,u,hu,hT,hy,Pressure.motion_momentum dom u ((Lp.memLp (E f)).ae_eq heq)⟩

end SingleControl.Theorems
