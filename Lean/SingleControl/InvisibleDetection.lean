module
public import SingleControl.InvisibleMass
public import SingleControl.MirrorCriterion

/-! # Generic detection and isolated zeros of the nonlinear moment -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

open EndpointRank Planar.ArcControl Reflection
variable {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ} {a : ℝ}

/-- The scalar measurement is taken on the actual trajectory. -/
def Detects (dom : Domain Ω Γ) (p : Densities c) (φ : ℝ → ℝ)
    (ν : ℝ) (u : space a T true) : Prop :=
  ∃ y, wallEnd p φ ν a T 0 0 u y ∧ ⟪val Ω y,val Ω (Wall.KOne dom)⟫_ℝ ≠ 0

theorem symmetric_silent (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ)
    {S : Mirror} (h : Symmetric S p φ) (hν : 0 < ν) (ha : 0 < a) (hat : a < T) :
    ∀ u : space a T true, ¬Detects dom p φ ν u := by
  rintro u ⟨y,⟨s,h0,hT⟩,hy⟩
  exact hy (hT ▸ h.obstruction dom hφ.smooth.continuous hν (ha.trans hat) s h0)

theorem exact_detection (dom : Domain Ω Γ) (h : Wall.Controls p φ)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) :
    ∃ (u : space a T true) (y : X Ω), wallEnd p φ ν a T 0 0 u y ∧
      ⟪val Ω y,val Ω (Wall.KOne dom)⟫_ℝ = ‖val Ω (Wall.KOne dom)‖^2 := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let L := (ContinuousLinearMap.toSpanSingleton ℝ e).comp (observe dom)
  obtain ⟨y,⟨α,hα,he⟩,_,hL⟩ := h ν T a 1 1 hν ha.le hat one_pos one_pos
    0 (Solenoidal Ω).zero_mem 0 MemLp.zero 1 le_rfl L (Wall.KOne dom)
  have hi := (window_integral ha.le hα.smooth.continuous hα.support).trans hα.zero
  refine ⟨bundle α hα.smooth hα.support (fun _ => hi),y,he,?_⟩
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hL
  simpa [L,e,observe_apply] using hc

theorem isolated {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {q : A → ℝ} (hq : AnalyticOnNhd ℝ q univ) {v : A} (hv : q v ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, q (t • v) ≠ 0 := by
  have ht : AnalyticOnNhd ℝ (fun t : ℝ => q (t • v)) univ :=
    fun t _ => (hq _ (mem_univ _)).comp (f := fun r : ℝ => r • v)
      (analyticAt_id.smul analyticAt_const)
  refine ((ht 0 (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero).resolve_left ?_
  intro he
  have he' := ht.eq_of_eventuallyEq analyticOnNhd_const (z₀ := 0) he
  exact hv (by simpa using congrFun he' 1)

def GenericDetection (dom : Domain Ω Γ) (p : Densities c)
    (φ : ℝ → ℝ) (ν a T : ℝ) : Prop :=
  let D := {u : space a T true | Detects dom p φ ν u}
  IsOpen D ∧ Dense D ∧ 0 ∉ D ∧
    (∀ u ∈ D, ∀ᶠ t : ℝ in 𝓝[≠] 0, t • u ∈ D) ∧
    ∀ N ∈ 𝓝 (0 : space a T true), ∃ u ∈ N, u ∈ D

theorem generic_of_one (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T)
    {u : space a T true} (hu : Detects dom p φ ν u) :
    GenericDetection dom p φ ν a T := by
  obtain ⟨_,P,_,h0,han,he,_⟩ := modal_law dom p hφ hν ha hat
  let q := observe dom ∘ P
  let i := weaken a T true
  have hq : AnalyticOnNhd ℝ q univ := fun z hz => ((observe dom).analyticAt _).comp (han z hz)
  have hd (v : space a T true) : Detects dom p φ ν v ↔ q (i v) ≠ 0 := by
    constructor
    · rintro ⟨y,hy,hn⟩
      change observe dom (P (weaken a T true v)) ≠ 0
      rwa [(he _ _).mp hy,observe_apply]
    · intro hn
      exact ⟨_,(he v _).mpr rfl,by rw [← observe_apply]; exact hn⟩
  obtain ⟨ho,hden⟩ := EndpointRank.open_dense (A := Coeff a T true) (B := space a T true)
    hq i ((hd u).mp hu)
  have eq : {v : space a T true | Detects dom p φ ν v} = {v | q (i v) ≠ 0} := Set.ext hd
  unfold GenericDetection
  rw [eq]
  refine ⟨ho,hden,by simp [q,h0],?_,?_⟩
  · intro v hv
    filter_upwards [isolated hq (v := i v) hv] with t ht
    change q (i (t • v)) ≠ 0
    rw [map_smul]
    exact ht
  · intro N hN
    exact mem_closure_iff_nhds.mp (hden 0) N hN

/-- The detection argument uses exactly the steering conclusion (iii).
In particular it applies to any profile for which (iii) has been established. -/
theorem generic_of_control (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ) (h : Wall.Controls p φ)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) :
    GenericDetection dom p φ ν a T := by
  obtain ⟨u,y,hy,he⟩ := exact_detection dom h hν ha hat
  exact generic_of_one dom hφ hν ha hat (u := u)
    ⟨y,hy,by rw [he]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr (Wall.KOne_ne_zero dom))⟩

theorem generic_inlet (dom : Domain Ω Γ) (p : Densities c)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) :
    GenericDetection dom p p.u ν a T :=
  generic_of_control dom (Inlet.inlet_trace p) (standard_steering dom p).1 hν ha hat

end SingleControl.Invisible
