module
public import SingleControl.EnergyPropagator
public import Planar.WallEvolution.Interaction
public import Planar.TwoDisk.Rule

/-! # Stationary interaction and rotation in either bounded-domain topology -/

@[expose] public noncomputable section
namespace SingleControl.Stationary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution AngularExample Shifts
open SingleControl.Energy
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {kind : Forcing} {V : Data Ω}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : ℝ}
  {j : X Ω →L[ℝ] Z} {E : Submodule ℝ Z}

theorem path (hV : V ∈ valid dom) (S : ℝ) : Energy.Path dom (fixed V) S := by
  obtain ⟨D,hd,he⟩ := valid_advection hV hV
  exact of_driven (stationary hV hd he S)

theorem reverse {x y : Z} (hV : V ∈ valid dom) (hS : 0 < S)
    (h : (x,y) ∈ Graph j (path hV S) (left_mem_Icc.mpr hS.le)) :
    (y,x) ∈ Graph j (path ((valid dom).neg_mem hV) S) (left_mem_Icc.mpr hS.le) := by
  let hs := left_mem_Icc.mpr hS.le
  let U := evolution (path hV S).rich hs
  let hm := (valid dom).neg_mem hV
  let T := Graph j (path hm S) hs
  have he : range (fun v => (j v,j (U v))) ⊆ Prod.swap ⁻¹' T := by
    rintro _ ⟨v,rfl⟩
    have hr := reverse_response (response (path hV S).rich hs v)
    have hi := (graph (path hm S).rich hs).mp hr
    exact subset_closure ⟨U v,Prod.ext rfl (congrArg j hi)⟩
  have hc : IsClosed T := isClosed_closure
  exact closure_minimal he (hc.preimage continuous_swap) h

theorem reverse_to {x y : Z} {W : Data Ω} (hV : V ∈ valid dom) (hW : W ∈ valid dom)
    (he : -V = W) (hS : 0 < S)
    (h : (x,y) ∈ Graph j (path hV S) (left_mem_Icc.mpr hS.le)) :
    (y,x) ∈ Graph j (path hW S) (left_mem_Icc.mpr hS.le) := by
  subst W
  exact reverse hV hS h

theorem forward (h : Stable dom j kind E) (hV : V ∈ valid dom)
    (he : j (state dom V) ∈ E) (hb : j (convection dom V) ∈ E)
    (hS : 0 < S) {x y : Z} (hx : x ∈ E)
    (hg : (x,y) ∈ Graph j (path hV S) (left_mem_Icc.mpr hS.le)) : y ∈ E := by
  obtain ⟨D,hd,hD⟩ := valid_advection hV hV
  have hf := stationary hV hd hD S
  refine h S hS _ (path hV S) (constant_tests kind hf) he he ?_ _ _ _ _ hg hx
  intro t ht
  rw [drive_eq hf t ht,state,hD]
  exact hb

theorem interaction_rule (hc : IsClosed (E : Set Z)) (h : Stable dom j kind E)
    (hV : V ∈ valid dom) (he : j (state dom V) ∈ E) (hb : j (convection dom V) ∈ E)
    (W : Data Ω) (hw : W ∈ valid dom) (hi : j (state dom W) ∈ E) :
    j (interaction dom V W) ∈ E :=
  (WallEvolution.steady_interaction_rule (hc.preimage j.continuous) h.pull hV he hb).2 W hw hi

theorem energy_onto {A : Submodule ℝ (Solenoidal Ω)}
    (h : Stable dom (energy Ω) kind A) (hV : V ∈ valid dom)
    (he : energy Ω (state dom V) ∈ A) (hb : energy Ω (convection dom V) ∈ A)
    (hS : 0 < S) (y : Solenoidal Ω) :
    y ∈ A ↔ ∃ x ∈ A, propagator (path hV S) (left_mem_Icc.mpr hS.le) x = y := by
  have hs := left_mem_Icc.mpr hS.le
  constructor
  · intro hy
    have hm := (valid dom).neg_mem hV
    have hm' : energy Ω (state dom (-V)) ∈ A := by
      rw [state,Prod.fst_neg,map_neg,map_neg]
      exact A.neg_mem he
    have hb' : energy Ω (convection dom (-V)) ∈ A := by
      unfold convection selfAdvection
      rw [Prod.fst_neg,Prod.snd_neg,Prod.snd_neg,Prod.fst_neg,neg_apply,map_neg V.2.2.1,neg_neg]
      exact hb
    let x := propagator (path hm S) hs y
    have hg : (y,x) ∈ Graph (energy Ω) (path hm S) hs :=
      (graph_zero _ _ _ _).mpr rfl
    refine ⟨x,forward h hm hm' hb' hS hy hg,?_⟩
    have hr' := reverse_to hm hV (neg_neg _) hS hg
    exact ((graph_zero _ _ _ _).mp hr').symm
  rintro ⟨x,hx,rfl⟩
  exact forward h hV he hb hS hx ((graph_zero _ _ _ _).mpr rfl)

theorem rotation (hc : IsClosed (E : Set Z)) (h : Stable dom j kind E)
    (hV : V ∈ valid dom) {u v : Plane → Plane} {q α : ℂ} {r a : ℝ}
    (hu : Velocity dom V u) (hu' : ContDiff ℝ ∞ u)
    (hr : 0 < r) (hz : disk (Complex.equivRealProdCLM q) r ⊆ Ω)
    (hcore : TwoDisk.Core u q r a) (ha : a ≠ 0)
    (hv : TwoDisk.Supported (disk (Complex.equivRealProdCLM q) r) v)
    (hs : TwoDisk.Steady v) (hd : TwoDisk.Separates v q)
    (he : u+v ∈ TwoDisk.wall (E.comap j.toLinearMap)) (hb : j (convection dom V) ∈ E)
    (hα : ‖α‖ = 1) :
    u + TwoDisk.rotate q α v ∈ TwoDisk.wall (E.comap j.toLinearMap) :=
  TwoDisk.local_rotation_rule (hc.preimage j.continuous) h.pull hV hu hu' hr hz hcore ha hv hs hd
    he hb hα

end SingleControl.Stationary
