module
public import SingleControl.Theorems.VortexTurn
public import SingleControl.EnergyPath

/-! # Half-turn in a translated chart and the bounded order-one space -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Vortex
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Dependency Planar.Interior Shifts TwoDisk WallEvolution
open scoped ContDiff

variable {a : ℝ} {A M C u v : Plane → Plane} {z : Plane} {Ω Γ : Set Plane}

theorem shifted_independent (z : Plane) (hi : LinearIndependent ℝ ![u,v]) :
    LinearIndependent ℝ ![moveChart z u,moveChart z v] := by
  obtain ⟨hn,he⟩ := linearIndependent_fin2.mp hi
  apply linearIndependent_fin2.mpr
  refine ⟨move_ne_zero (show v ≠ 0 from hn) z,?_⟩
  intro t e
  change t • moveChart z v = moveChart z u at e
  apply he t
  change t • v = u
  funext y
  have h : t • v (y+z-z) = u (y+z-z) := congrFun e (y+z)
  rwa [add_sub_cancel_right] at h

theorem extend_eq (hu : Supported Ω u) (hv : Supported Ω v) (h : EqOn u v Ω) : u = v := by
  funext y
  by_cases hy : y ∈ Ω
  · exact h hy
  exact (image_eq_zero_of_notMem_tsupport (mt (fun h => hu.inside h) hy)).trans
    (image_eq_zero_of_notMem_tsupport (mt (fun h => hv.inside h) hy)).symm

theorem zero_of_vanish (hv : Supported Ω v) (h : EqOn v 0 Ω) : v = 0 := by
  funext y
  by_cases hy : y ∈ Ω
  · exact h hy
  exact image_eq_zero_of_notMem_tsupport (mt (fun h => hv.inside h) hy)

section
variable (h : Setup (disk 0 (3*a)) a (Centres.p a) (a/8) (a/20) (2*a) 1 1 A M C)
include h

theorem shifted_supported (hi : disk z (3*a) ⊆ Ω) :
    Supported Ω (moveChart z (A+M+C)) ∧ Supported Ω (moveChart z (increment M C)) := by
  have hm := h.pair.turn h.geo.large (by simp : ‖(-1:ℂ)‖ = 1)
  have hd := (hm.sub h.pair).mono h.inside
  exact ⟨(move_inside h.whole z).mono (by rw [add_zero]; exact hi),
    (move_inside hd z).mono (by rw [add_zero]; exact hi)⟩

theorem shifted_mem {E : Submodule ℝ (Plane → Plane)} (hi : disk z (3*a) ⊆ Ω)
    (hr : Rotates Ω E) (hw : moveChart z (A+M+C) ∈ E) :
    moveChart z (turned A M C) ∈ E ∧ moveChart z (increment M C) ∈ E :=
  rotated_mem h (rotates_in_chart hr hi) hw

end

local notation "μ" => volume.restrict Ω

theorem jet_independent (dom : Domain Ω Γ) (hu : Supported Ω u) (hv : Supported Ω v)
    (hi : LinearIndependent ℝ ![u,v]) {W D : X Ω}
    (hw : ⇑(val Ω W) =ᵐ[μ] vectorEquiv ∘ u)
    (hd : ⇑(val Ω D) =ᵐ[μ] vectorEquiv ∘ v) : LinearIndependent ℝ ![W,D] := by
  obtain ⟨hn,he⟩ := linearIndependent_fin2.mp hi
  apply linearIndependent_fin2.mpr
  constructor
  · intro e
    change D = 0 at e
    rw [e,map_zero] at hd
    have hh : v =ᵐ[μ] 0 := by
      filter_upwards [hd,Lp.coeFn_zero Vec 2 μ] with y h₁ h₂
      apply vectorEquiv.injective
      exact h₁.symm.trans (h₂.trans (map_zero vectorEquiv).symm)
    apply hn
    exact zero_of_vanish hv (Measure.eqOn_open_of_ae_eq hh dom.isOpen
      hv.smooth.continuous.continuousOn continuous_const.continuousOn)
  · intro t e
    change t • D = W at e
    rw [← e,map_smul] at hw
    have hh : t • v =ᵐ[μ] u := by
      filter_upwards [hw,hd,Lp.coeFn_smul t (val Ω D)] with y h₁ h₂ h₃
      apply vectorEquiv.injective
      rw [Pi.smul_apply,map_smul]
      exact ((congrArg (t • ·) h₂).symm.trans h₃.symm).trans h₁
    apply he t
    exact extend_eq (hv.smul t) hu (Measure.eqOn_open_of_ae_eq hh dom.isOpen
      (hv.smul t).smooth.continuous.continuousOn hu.smooth.continuous.continuousOn)

/-- The actual three-vortex field W and its half-turn Wπ in the
constant-force order-one space of the single generator W. -/
theorem bounded (dom : Domain Ω Γ) (ha : 0 < a) (hi : disk z (3*a) ⊆ Ω) :
    ∃ W Wπ : X Ω,
      ⇑(val Ω W) =ᵐ[μ] SingleControl.Interior.formula a z ∧
      ⇑(val Ω Wπ) =ᵐ[μ] vectorEquiv ∘ moveChart z (turned (outer a) (middle a) (seed a)) ∧
      ⇑(val Ω (Wπ-W)) =ᵐ[μ] vectorEquiv ∘ moveChart z (increment (middle a) (seed a)) ∧
      Wπ ∈ Energy.space dom (Energy.identity Ω) .constant {W} ∧
      Wπ-W ∈ Energy.space dom (Energy.identity Ω) .constant {W} ∧
      Wπ-W ≠ 0 ∧ LinearIndependent ℝ ![W,Wπ-W] := by
  have h := physical_setup ha
  obtain ⟨hu,hv⟩ := shifted_supported h hi
  obtain ⟨W,hw,_⟩ := hu.jet dom
  have hw' : moveChart z (outer a+middle a+seed a) ∈ wall (generated dom {W}) :=
    ⟨W,Returns.contains (rule dom) {W} (mem_singleton W),hw⟩
  have hr := wall_rotates (Returns.closed (rule dom) {W}) (Returns.stable (rule dom) {W})
  obtain ⟨⟨Wπ,hm,hπ⟩,_⟩ := shifted_mem h hi hr hw'
  have hd : ⇑(val Ω (Wπ-W)) =ᵐ[μ] vectorEquiv ∘ moveChart z (increment (middle a) (seed a)) := by
    rw [← difference (outer a),map_sub,map_sub]
    filter_upwards [hπ,hw,Lp.coeFn_sub (val Ω Wπ) (val Ω W)] with y h₁ h₂ h₃
    rw [h₃,Pi.sub_apply,h₁,h₂]
    simp only [Function.comp_apply,Pi.sub_apply,map_sub]
  have hl := jet_independent dom hu hv (shifted_independent z (independent h)) hw hd
  simp only [Energy.constant_one]
  refine ⟨W,Wπ,?_,hπ,hd,hm,(generated dom {W}).sub_mem hm
    (Returns.contains (rule dom) {W} (mem_singleton W)),(linearIndependent_fin2.mp hl).1,hl⟩
  rw [SingleControl.Interior.formula_eq ha]
  refine hw.trans (EventuallyEq.of_eq ?_)
  funext y
  rw [Profile.W,Function.comp_apply,Function.comp_apply,raw_translate,raw_sum]
  rfl

end SingleControl.Theorems.Vortex
