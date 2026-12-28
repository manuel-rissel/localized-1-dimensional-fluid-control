module
public import SingleControl.InteriorFamilies
public import Planar.AngularExample.Weight

/-!
# Euler returns in the two bounded-domain topologies

The same smooth paths are tested in both spaces. The graph of each
linearized evolution is closed in the chosen topology before testing the
return condition. In order one this is the graph of the original bounded
operator. The construction also makes sense in the weaker energy norm.
-/
@[expose] public noncomputable section
namespace SingleControl.Energy
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution AngularExample
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 1200000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ}
  {Y : Motion Ω} {D : Data Ω} {S s : ℝ} {p : Four} {c : ℝ}
local notation "μ" => volume.restrict Ω

inductive Forcing
  | constant
  | varying

/-- A smooth Euler path, in vorticity coordinates. All the curls along
the path have a common compact interior support. -/
structure Path (dom : Domain Ω Γ) (Y : Motion Ω) (S : ℝ) : Prop where
  admissible : ∀ t ∈ Icc 0 S, Y.q t ∈ valid dom
  smooth : ∃ V : ℝ → Plane → Plane, ContDiff ℝ ∞ (Function.uncurry V) ∧
    ∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t)
  vorticity : ∃ g : ℝ → Plane → ℝ, ContDiff ℝ ∞ (Function.uncurry g) ∧
    ∃ A : Set Plane, IsCompact A ∧ A ⊆ Ω ∧
      ∀ t ∈ Icc 0 S, tsupport (g t) ⊆ A ∧ ⇑(Y.q t).1 =ᵐ[μ] g t

theorem of_driven (h : Driven dom Y D S) : Path dom Y S :=
  ⟨fun t ht => (h.euler t ht).1,h.smooth,h.vorticity⟩

theorem Path.rich (h : Path dom Y S) : Rich dom Y S := by
  obtain ⟨V,hv,hu⟩ := h.smooth
  refine WallFlow.rich dom hv ?_ hu
  intro t ht x hx
  obtain ⟨q,hq⟩ := h.admissible _ ht
  have hv' := hu _ ht
  rw [← hq] at hv'
  obtain ⟨f,hf⟩ := q.property
  obtain ⟨g,hg,hz,_,hg'⟩ := dom.smooth_stream hf.1 hf.2.2.2.symm
  have hvel : Extension.field g =ᵐ[μ] V t := by
    filter_upwards [hg',hv'] with y hy h
    rw [Function.comp_apply] at hy
    rw [SmoothTrace.field_eq,← hy]
    exact h
  have hf' := (Extension.field_smooth hg).continuous
  have hw := (smooth_slice hv t).continuous
  have e := (Measure.eqOn_open_of_ae_eq hvel dom.isOpen hf'.continuousOn
    hw.continuousOn).closure hf' hw hx.1
  rw [← e]
  exact stream_tangent dom hg hz x hx

/-- Recover the velocity D(t) from the vorticity equation. -/
def drive (dom : Domain Ω Γ) (Y : Motion Ω) (t : ℝ) : X Ω :=
  reconstruction dom.curl_bijective (Y.r t + selfAdvection (Y.q t))

theorem drive_eq (h : Driven dom Y D S) (t : ℝ) (ht : t ∈ Icc 0 S) :
    drive dom Y t = state dom D := by
  rw [drive,(h.euler t ht).2,selfAdvection,sub_add_cancel]
  rfl

def Tests (kind : Forcing) (dom : Domain Ω Γ) (Y : Motion Ω) (S : ℝ) : Prop :=
  kind = .varying ∨ ∃ D : Data Ω, Driven dom Y D S

theorem constant_tests (kind : Forcing) (h : Driven dom Y D S) : Tests kind dom Y S :=
  .inr ⟨D,h⟩

/-- Mass and angular moment are conserved along the linearized equation
for every smooth path. The argument uses the validity of each time slice. -/
theorem variation_bound (hc : ∀ x ∈ frontier Ω, p.eval x = c) (hs : s ∈ Icc 0 S)
    (hy : Path dom Y S) {P : Motion Ω} {ε : ℝ} (hp : Approx dom Y s S P ε) :
    ‖test dom p (P.q S).1 - test dom p (P.q s).1‖ ≤ ‖test dom p‖ * ε * ‖S-s‖ := by
  let F (t : ℝ) := test dom p (P.q t).1
  let d (t : ℝ) := test dom p (P.r t)
  have hd (t) (_ : t ∈ Icc s S) : HasDerivWithinAt F (d t) (Icc s S) t :=
    ((test dom p).hasFDerivAt.comp_hasDerivAt t (P.deriv t)).hasDerivWithinAt
  have he (t) (ht : t ∈ Icc s S) : ‖d t‖ ≤ ‖test dom p‖ * ε := by
    have hv := hy.admissible t ⟨hs.1.trans ht.1,ht.2⟩
    have h := test_linearized hc hv (hp t ht).1
    have ha := ((test dom p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hp t ht).2.le (norm_nonneg _))
    rw [defect,zero_smul,zero_sub,map_sub,map_neg,h,neg_zero,zero_sub,norm_neg] at ha
    exact ha
  exact (convex_Icc s S).norm_image_sub_le_of_norm_hasDerivWithin_le hd he
    (left_mem_Icc.mpr hs.2) (right_mem_Icc.mpr hs.2)

theorem conserved_path (hc : ∀ x ∈ frontier Ω, p.eval x = c) (hs : s ∈ Icc 0 S)
    (hy : Path dom Y S) {v z : X Ω} (hr : Response dom Y s S v z) :
    test dom p (curl Ω z) = test dom p (curl Ω v) := by
  obtain ⟨P,hP,hi,he⟩ := seq_response hr
  have hl := ((test dom p).continuous.continuousAt.tendsto.comp he).sub
    ((test dom p).continuous.continuousAt.tendsto.comp hi)
  have hn := (radius_limit.const_mul ‖test dom p‖).mul_const ‖S-s‖
  rw [mul_zero,zero_mul] at hn
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' hl.norm hn
    (fun n => variation_bound hc hs hy (hP n))))

theorem path_invariant (hc : ∀ x ∈ frontier Ω, p.eval x = c) (h : Path dom Y S)
    (hs : s ∈ Icc 0 S) (v : X Ω) :
    observe dom p (evolution h.rich hs v) = observe dom p v :=
  conserved_path hc hs h (response h.rich hs v)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The linearized propagator graph in either topology. -/
def Graph (j : X Ω →L[ℝ] V) (h : Path dom Y S) (hs : s ∈ Icc 0 S) : Set (V × V) :=
  closure (range fun v => (j v,j (evolution h.rich hs v)))

/-- Definition 4.1. A time-dependent force is required to belong to the
subspace at every time. Only the two endpoints of Y are tested. -/
def Stable (dom : Domain Ω Γ) (j : X Ω →L[ℝ] V) (kind : Forcing) (E : Submodule ℝ V) : Prop :=
  ∀ S : ℝ, 0 < S → ∀ (Y : Motion Ω) (h : Path dom Y S), Tests kind dom Y S →
    j (state dom (Y.q 0)) ∈ E → j (state dom (Y.q S)) ∈ E →
    (∀ t ∈ Icc 0 S, j (drive dom Y t) ∈ E) →
    ∀ (s : ℝ) (hs : s ∈ Icc 0 S) (x y : V), (x,y) ∈ Graph j h hs → x ∈ E → y ∈ E

def admissible (dom : Domain Ω Γ) (j : X Ω →L[ℝ] V)
    (kind : Forcing) (H : Set (X Ω)) (E : Submodule ℝ V) : Prop :=
  (∀ w ∈ H, j w ∈ E) ∧ IsClosed (E : Set V) ∧ Stable dom j kind E

def space (dom : Domain Ω Γ) (j : X Ω →L[ℝ] V) (kind : Forcing) (H : Set (X Ω)) :=
  sInf {E | admissible dom j kind H E}

variable {j : X Ω →L[ℝ] V} {kind : Forcing} {H : Set (X Ω)} {E : Submodule ℝ V}

theorem minimal (he : admissible dom j kind H E) : space dom j kind H ≤ E :=
  sInf_le he

theorem admissible_space (dom : Domain Ω Γ) (j : X Ω →L[ℝ] V)
    (kind : Forcing) (H : Set (X Ω)) : admissible dom j kind H (space dom j kind H) := by
  refine ⟨fun w hw => Submodule.mem_sInf.mpr fun _ ha => ha.1 w hw,?_,?_⟩
  · rw [space,Submodule.coe_sInf]
    exact isClosed_biInter fun _ h => h.2.1
  intro S hS Y h ht h₀ h₁ hf s hs x y hxy hx
  exact Submodule.mem_sInf.mpr fun _ ha =>
    ha.2.2 S hS Y h ht (minimal ha h₀) (minimal ha h₁) (fun t ht' => minimal ha (hf t ht'))
      s hs x y hxy (minimal ha hx)

/-- Pulling back to H¹ recovers the constant-force return rule even
when E is closed only in energy. -/
theorem Stable.pull (he : Stable dom j kind E) :
    Returns.Stable (rule dom) (E.comap j.toLinearMap) := by
  rintro _ _ _ _ ⟨S,hS,Y,D,h,s,hs,rfl,rfl,rfl,rfl⟩ h₀ h₁ hd v hv
  refine he S hS Y (of_driven h) (constant_tests kind h) h₀ h₁ ?_ s hs _ _
    (subset_closure ⟨v,rfl⟩) hv
  intro t ht
  rw [drive_eq h t ht]
  exact hd

theorem invariant_kernel (dom : Domain Ω Γ) (j : X Ω →L[ℝ] V) (kind : Forcing)
    (L : V →L[ℝ] ℝ) (hL : ∀ S Y (h : Path dom Y S) s (hs : s ∈ Icc 0 S) v,
      L (j (evolution h.rich hs v)) = L (j v)) :
    Stable dom j kind L.ker := by
  intro S _ Y h _ _ _ _ s hs x y hxy hx
  have he : Graph j h hs ⊆ {p : V × V | L p.2 = L p.1} := by
    apply closure_minimal
    · rintro _ ⟨v,rfl⟩
      exact hL S Y h s hs v
    · exact isClosed_eq (L.continuous.comp continuous_snd) (L.continuous.comp continuous_fst)
  exact (show L y = L x from he hxy).trans hx

def identity (Ω : Set Plane) := ContinuousLinearMap.id ℝ (X Ω)

theorem graph_one (h : Path dom Y S) (hs : s ∈ Icc 0 S) (x y : X Ω) :
    (x,y) ∈ Graph (identity Ω) h hs ↔ y = evolution h.rich hs x := by
  constructor
  · intro hxy
    exact closure_minimal (t := {p : X Ω × X Ω | p.2 = evolution h.rich hs p.1})
      (by rintro _ ⟨v,rfl⟩; rfl)
      (isClosed_eq continuous_snd ((evolution h.rich hs).continuous.comp continuous_fst)) hxy
  · rintro rfl
    exact subset_closure ⟨x,rfl⟩

/-- Identification with the pre-existing constant-force space. -/
theorem constant_one (dom : Domain Ω Γ) (H : Set (X Ω)) :
    space dom (identity Ω) .constant H = generated dom H := by
  obtain ⟨hi,hc,hs⟩ := admissible_space dom (identity Ω) .constant H
  refine le_antisymm (minimal ?_) (Returns.minimal hc (fun v hv => hi v hv) hs.pull)
  refine ⟨fun v hv => Returns.contains (rule dom) H hv,Returns.closed (rule dom) H,?_⟩
  intro S hS Y h ht h₀ h₁ hf s hs x y hxy hx
  rcases ht with hfalse|⟨D,hd⟩
  · cases hfalse
  rw [(graph_one h hs x y).mp hxy]
  have hD := hf 0 (left_mem_Icc.mpr hS.le)
  rw [drive_eq hd] at hD
  · exact Returns.stable (rule dom) H _ _ _ _
      ⟨S,hS,Y,D,hd,s,hs,rfl,rfl,rfl,rfl⟩ h₀ h₁ hD _ hx
  · exact left_mem_Icc.mpr hS.le

end SingleControl.Energy
