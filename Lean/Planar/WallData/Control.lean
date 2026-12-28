module

public import Planar.WallData.Formula

/-! # Smooth controls with balanced normal flux in arclength coordinates -/

@[expose] public noncomputable section
namespace Planar.WallData
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Planar.FreeControl
open scoped ENNReal
variable {dom : Domain Ω Γ} {ν T t : ℝ} {F : ℝ → H Ω}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {Q : Type*} [TopologicalSpace Q] {P : Type*} [TopologicalSpace P]

variable {ψ : Plane → ℝ}
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

open Planar.ArcControl
variable {x : Plane} {f g q : Plane → ℝ}

open Metric
variable {c : Wall dom}

variable {N φ : Q → ℝ → Plane → ℝ}

namespace Wall
variable (c : Wall dom)

def restriction (q : Plane → ℝ) := q ∘ c.path

def Balanced (q : Plane → ℝ) : Prop :=
  (∫ r in (0:ℝ)..c.L, c.restriction q r) = 0

theorem periodic_restriction (q : Plane → ℝ) : Function.Periodic (c.restriction q) c.L :=
  fun s => congrArg q (c.periodic s)

theorem induces (q : Plane → ℝ) (a : Plane → ℝ)
    (hq : Continuous (c.restriction q)) (ha : ContDiff ℝ ∞ a)
    (he : ∀ s, a (c.path s) = integrate (c.restriction q) s) :
    EqOn (normal dom a) q (frontier Ω) := by
  intro y hy
  obtain ⟨t,_,rfl⟩ := c.covers hy
  have hd : HasDerivAt (a ∘ c.path) (-normal dom a (c.path t)) t :=
    normal_deriv c.w ha c.start t
  rw [show a ∘ c.path = integrate (c.restriction q) from funext he] at hd
  exact neg_inj.mp (hd.unique (integrate_deriv hq t))

theorem primitive_exists (hq : ContDiff ℝ ∞ (c.restriction q)) (hb : c.Balanced q) :
    ∃ a : Plane → ℝ, ContDiff ℝ ∞ a ∧ EqOn (normal dom a) q (frontier Ω) := by
  obtain ⟨E⟩ := c.extension
  have hs : ∀ u, ContDiff ℝ ∞ (u : ℝ → ℝ) → ContDiff ℝ ∞ (E.apply u) := by
    intro u hu
    exact (E.formula.joint (f := fun _ : Unit => u) (fun _ => hu)
      (hu.continuous.comp continuous_snd)
      ((hu.continuous_deriv (by simp)).comp continuous_snd)).smooth ()
  have ha := hs _ (integrate_smooth hq)
  exact ⟨_,ha,c.induces q _ hq.continuous ha (E.right _
    (integrate_periodic hq.continuous (c.periodic_restriction q) hb))⟩

/-- The boundary case in Lemma 3.1. Only the zero integral of the
prescribed flux is required in addition to smoothness. -/
theorem lemma_3_1 (hq : ContDiff ℝ ∞ (c.restriction q)) (hb : c.Balanced q) :
    ∃ U, IsPotential dom q U ∧ (∀ V, IsPotential dom q V → V = U) ∧
      ∀ w : Scalar Ω, ∀ v : H1 Ω, Prescribed dom q v ∧ IsCurl v w ↔ v = U + dom.tangent w := by
  obtain ⟨a,ha,he⟩ := c.primitive_exists hq hb
  have h := isPotential dom ha he
  refine ⟨_,h,fun _ hv => hv.unique h,fun w v => ?_⟩
  obtain ⟨hp,hc,hu⟩ := h.reconstruction w
  exact ⟨fun r => hu v r.1 r.2,fun hx => hx.symm ▸ And.intro hp hc⟩

def along (N : Q → ℝ → Plane → ℝ) (p : Q × ℝ) := c.restriction (N p.1 p.2)

theorem extend_eq {f g : Plane → ℝ} (he : ∀ t, f (c.path t) = g (c.path t)) :
    EqOn f g (frontier Ω) := by
  intro y hy
  obtain ⟨t,_,rfl⟩ := c.covers hy
  exact he t

end Wall

/-- Families of spatially smooth traces. Only the displayed derivatives
need to vary continuously with the parameter and time. In particular the
usual smooth topology of the controls suffices. -/
structure Controls (c : Wall dom) (T : ℝ) (N φ : Q → ℝ → Plane → ℝ) : Prop where
  balanced : ∀ q t, t ∈ Icc 0 T → c.Balanced (N q t)
  smoothN : ∀ p, ContDiff ℝ ∞ (c.along N p)
  smoothφ : ∀ p, ContDiff ℝ ∞ (c.along φ p)
  valueN : Continuous (fun z : (Q × ℝ) × ℝ => c.along N z.1 z.2)
  valueφ : Continuous (fun z : (Q × ℝ) × ℝ => c.along φ z.1 z.2)
  firstN : Continuous (fun z : (Q × ℝ) × ℝ => deriv (c.along N z.1) z.2)
  firstφ : Continuous (fun z : (Q × ℝ) × ℝ => deriv (c.along φ z.1) z.2)
  time : ∀ q s, Differentiable ℝ (fun r => c.along φ (q,r) s)
  dt : Continuous (fun z : (Q × ℝ) × ℝ => deriv (fun r => c.along φ (z.1.1,r) z.2) z.1.2)

theorem Controls.lift (h : Controls c T N φ) :
    ∃ d : Data Q, ∀ q, d.Realizes dom q T (N q) (φ q) := by
  obtain ⟨E⟩ := c.extension
  have ha := E.formula.integrate_twice h.smoothN h.valueN h.firstN
  have hg := E.formula.joint h.smoothφ h.valueφ h.firstφ
  let g' (p : Q × ℝ) (s : ℝ) := deriv (fun r => c.along φ (p.1,r) s) p.2
  let d : Data Q := {
    a := fun q t => E.apply (integrate (c.along N (q,t)))
    g := fun q t => E.apply (c.along φ (q,t))
    g' := fun q t => E.apply (g' (q,t))
    smooth := fun q t => ha.smooth (q,t)
    trace := fun q t => hg.smooth (q,t)
    dtime := fun q t x => E.formula.dtime (g := fun r => c.along φ (q,r))
      (g' := g' (q,t)) (fun s => (h.time q s t).hasDerivAt) x
    first := ha.first
    second := ha.next.first
    value := hg.continuous
    space := hg.first
    time := E.formula.continuous (f := g') h.dt }
  refine ⟨d,fun q => ⟨fun t ht => ?_,fun t _ => ?_⟩⟩
  · have hc := (h.smoothN (q,t)).continuous
    exact c.induces _ _ hc (d.smooth q t) (E.right _
      (integrate_periodic hc (c.periodic_restriction (N q t)) (h.balanced q t ht)))
  · exact c.extend_eq (E.right _ (c.periodic_restriction (φ q t)))

end Planar.WallData
