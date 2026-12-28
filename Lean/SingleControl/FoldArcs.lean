module
public import SingleControl.FoldTest
public import SingleControl.FoldMove
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Frenet comparison for arcs with arbitrary orientations -/
@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Rigidity SingleControl.Separate SingleControl.Tied
open FlowAnalysis.PlanarHarmonic
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι}

def aligned (A : Arc) (e d : ℝ) : Arc :=
  ⟨fun s => flipY e (A.point (e*s+d)),fun s => A.nx (e*s+d),fun s => e*A.ny (e*s+d)⟩

theorem aligned_frenet {A : Arc} {κ : ℝ → ℝ} {I J : Set ℝ} {e d : ℝ}
    (he : e = 1 ∨ e = -1) (h : Frenet A κ I) (hi : ∀ t ∈ J, e*t+d ∈ I)
    (hk : ∀ t ∈ J, κ (e*t+d) = κ t) : Frenet (aligned A e d) κ J := by
  have aux {f : ℝ → ℝ} {v t : ℝ} (hf : HasDerivAt f v (e*t+d)) :
      HasDerivAt (fun s => f (e*s+d)) (v*e) t := by
    simpa only [Function.comp_def,mul_one] using
      hf.comp t (((hasDerivAt_id' t).const_mul e).add_const d)
  have aux' {f : ℝ → ℝ} {v t : ℝ} (hf : HasDerivAt f v (e*t+d)) :
      HasDerivAt (fun s => e*f (e*s+d)) v t := by
    convert (aux hf).const_mul e using 1
    rcases he with rfl|rfl <;> simp
  constructor
  · intro s hs
    have hu := h.unit _ (hi _ hs)
    change A.nx _ ^ 2 + (e*A.ny _)^2 = 1
    rw [mul_pow, show e^2 = 1 by rcases he with rfl|rfl <;> norm_num, one_mul]
    exact hu
  · intro s hs
    simpa only [aligned,flip_apply,neg_mul,mul_neg,mul_comm] using aux (h.dx _ (hi _ hs))
  · intro s hs
    exact aux' (h.dy _ (hi _ hs))
  · intro s hs
    rw [← hk s hs]
    simpa only [aligned, mul_left_comm, mul_comm, mul_assoc, neg_mul, mul_neg] using aux (h.dnx _ (hi _ hs))
  · intro s hs
    rw [← hk s hs]
    exact aux' (h.dny _ (hi _ hs))

structure Placement (F : Family dom p ι) where
  S : ι → Move
  base : S F.base = Move.identity
  sign : ∀ j, (S j).e = F.e j
  point : ∀ j t, t ∈ Ioo F.a F.b → (S j).act (c.ξ t) = c.ξ (F.e j*t+F.d j)
  normal : ∀ j t, t ∈ Ioo F.a F.b →
    (S j).L ((inlet c).normal t) = (inlet c).normal (F.e j*t+F.d j)

theorem place (F : Family dom p ι) : Nonempty (Placement F) := by
  have h (j : ι) : ∃ M : Move, (j = F.base → M = Move.identity) ∧ M.e = F.e j ∧
      (∀ t ∈ Ioo F.a F.b, M.act (c.ξ t) = c.ξ (F.e j*t+F.d j)) ∧
      (∀ t ∈ Ioo F.a F.b, M.L ((inlet c).normal t) = (inlet c).normal (F.e j*t+F.d j)) := by
    by_cases hj : j = F.base
    · subst j
      exact ⟨Move.identity,fun _ => rfl,F.e_base.symm,fun t _ => by
        simp [F.e_base,F.d_base,Move.identity_act], fun t _ => by
        simp [F.e_base,F.d_base,Move.identity_L]⟩
    have h₀ := frenet_inlet c
    have ha : Frenet (inlet c) (curvature (inlet c)) (Ioo F.a F.b) :=
      ⟨fun _ ht => h₀.unit _ (base_inside F ht),fun _ ht => h₀.dx _ (base_inside F ht),
        fun _ ht => h₀.dy _ (base_inside F ht),fun _ ht => h₀.dnx _ (base_inside F ht),
        fun _ ht => h₀.dny _ (base_inside F ht)⟩
    obtain ⟨R,hR⟩ := frenet_rigidity isOpen_Ioo isPreconnected_Ioo (nonempty_Ioo.mpr F.lt)
      ha (aligned_frenet (F.orient j) h₀ (F.inside j) (F.curv j))
    let M : Move := ⟨R,F.e j,F.orient j⟩
    refine ⟨M,fun h => (hj h).elim,rfl,?_,?_⟩
    · intro t ht
      rw [M.eq]
      exact (congrArg (flipY (F.e j)) (hR t ht).1).trans (flip_twice (F.orient j) _)
    · intro t ht
      exact (congrArg (flipY (F.e j)) (hR t ht).2).trans (flip_twice (F.orient j)
        ((inlet c).normal (F.e j*t+F.d j)))
  choose S hb he hp hn using h
  exact ⟨⟨S,hb _ rfl,he,hp,hn⟩⟩

end SingleControl.Fold

