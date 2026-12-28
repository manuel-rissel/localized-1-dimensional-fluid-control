module
public import SingleControl.SignedClasses
public import SingleControl.SeparateLevels
import Mathlib.Tactic.FieldSimp

/-! # Perturbing a signed trace at just one preimage of a regular height -/

@[expose] public noncomputable section
namespace SingleControl.Inlet
open Set Filter Planar.ArcControl LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ} {t : ℝ}

theorem isolating_bump (ht : 0 < t) (hr : Regular p t) (i : Fibre p t) :
    ∃ b : ContDiffBump i.val, tsupport b ⊆ Ioo 0 c.L ∧
      ∀ j : Fibre p t, i ≠ j → j.val ∉ tsupport b := by
  let S := {x | p.u x = t} \ {i.val}
  have hfin : S.Finite := (finite_level p ht hr).sdiff
  have hn : i.val ∈ Sᶜ := fun h => h.2 rfl
  obtain ⟨b,hb⟩ := Separate.Level.bump
    (inter_mem (isOpen_Ioo.mem_nhds (positive_preimage p ht i.property))
      (hfin.isClosed.isOpen_compl.mem_nhds hn))
  exact ⟨b,fun _ h => (hb h).1,fun j hj h => (hb h).2
    ⟨j.property,fun he => hj (Subtype.ext (Eq.symm he))⟩⟩

/-- Arbitrarily small positive multiples of one fixed smooth perturbation
satisfy the height test. Only the designated weight varies, and the full
exceptional set of scalars is finite. -/
theorem height_perturbations (p : Densities c) (hφ : Trace c φ) :
    ∃ (B : ℝ → ℝ) (S : Set ℝ), Trace c B ∧ tsupport B ⊆ Ioo 0 c.L ∧ S.Finite ∧
      ∀ a : ℝ, a ∉ S → Trace c (fun y => φ y + a * B y) ∧ HeightTest p (fun y => φ y + a * B y) := by
  obtain ⟨x,_,_,ht,hr,_⟩ := regular_level p (inlet_trace p) (standard_overlap p)
  let t := p.u x
  let i : Fibre p t := ⟨x,rfl⟩
  let _ : Fintype (Fibre p t) := (finite_level p ht hr).fintype
  obtain ⟨B,hb,hj⟩ := isolating_bump ht hr i
  let d := deriv p.u x * |deriv p.u x|
  have hd : d ≠ 0 := mul_ne_zero (hr x rfl) (abs_ne_zero.mpr (hr x rfl))
  let E := insert 0 (range (fun j : Fibre p t => weight p φ j.val))
  let S := (fun z : ℝ => z / d - φ x) '' E
  have hE : E.Finite := (finite_range _).insert _
  have hoff (y : ℝ) (hy : y ∉ Ioo 0 c.L) : B y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hy (hb h)
  refine ⟨B,S,⟨B.contDiff,hoff⟩,hb,hE.image _,fun a ha => ⟨⟨hφ.smooth.add
    (contDiff_const.mul B.contDiff),fun y hy => ?_⟩,t,ht,hr,i,?_⟩⟩
  · rw [hφ.off y hy,hoff y hy,mul_zero,add_zero]
  · have hw : weight p (fun y => φ y + a * B y) i.val ∉ E := by
      intro h
      apply ha
      refine ⟨_,h,?_⟩
      have he : B i.val = 1 := B.eventuallyEq_one.eq_of_nhds
      dsimp only [weight]
      rw [he,mul_one,mul_assoc]
      change (φ x + a) * d / d - φ x = a
      rw [mul_div_cancel_right₀ _ hd,add_sub_cancel_left]
    refine ⟨fun he => hw (Or.inl he),fun j hn he => hw (Or.inr ⟨j,?_⟩)⟩
    rw [he]
    simp only [weight,image_eq_zero_of_notMem_tsupport (hj j hn),mul_zero,add_zero]

theorem height_trace_dense (p : Densities c) (hφ : Trace c φ) :
    ∃ B : ℝ → ℝ, Trace c B ∧ tsupport B ⊆ Ioo 0 c.L ∧
      ∀ δ : ℝ, 0 < δ → ∃ a ∈ Ioo (0:ℝ) δ,
        Trace c (fun y => φ y + a * B y) ∧ HeightTest p (fun y => φ y + a * B y) := by
  obtain ⟨B,S,hB,hb,hfin,h⟩ := height_perturbations p hφ
  refine ⟨B,hB,hb,fun δ hδ => ?_⟩
  obtain ⟨a,ha,hn⟩ := (Ioo_infinite hδ).exists_notMem_finite hfin
  exact ⟨a,ha,h a hn⟩

end SingleControl.Inlet
