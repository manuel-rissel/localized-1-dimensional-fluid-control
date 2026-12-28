module
public import SingleControl.ConeHeatVariation

/-! # Finite pulse programs confined to a prescribed subinterval -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Cone.Rough
open SingleControl.Reset (Drive Gap)
set_option maxHeartbeats 750000
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ α : ℝ → ℝ} {h : Domain Ω Γ} {Y : H Ω} {T a d η ε b : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L] {A : L → ℝ → ℝ}
  {I J : Set ℝ}

variable {x y : ℝ}


section
variable {E : Type} [NormedAddCommGroup E]

def cut (x y : ℝ) (z : Lp E 2 (time T)) : Lp E 2 (time T) :=
  ((Lp.memLp z).indicator (s := Ioc x y) measurableSet_Ioc).toLp _

theorem cut_ae (x y : ℝ) (z : Lp E 2 (time T)) :
    ⇑(cut x y z) =ᵐ[time T] (Ioc x y).indicator ⇑z :=
  ((Lp.memLp z).indicator measurableSet_Ioc).coeFn_toLp

theorem cut_sub (x y : ℝ) (z w : Lp E 2 (time T)) :
    ‖cut x y z-cut x y w‖ ≤ ‖z-w‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cut_ae x y z,cut_ae x y w,Lp.coeFn_sub (cut x y z) (cut x y w),
    Lp.coeFn_sub z w] with t hz hw ht he
  rw [ht,he,Pi.sub_apply,Pi.sub_apply,hz,hw]
  by_cases h : t ∈ Ioc x y
  · rw [indicator_of_mem h,indicator_of_mem h]
  · simp [h]

theorem cut_continuous (x y : ℝ) : Continuous (cut (T := T) (E := E) x y) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  exact cut_sub _ _ _ _

theorem cut_eq (z : Lp E 2 (time T)) (h : ∀ᵐ t ∂time T, t ∉ Ioc x y → z t = 0) :
    cut x y z = z := by
  apply Lp.ext
  filter_upwards [h,cut_ae x y z] with t ht he
  by_cases h : t ∈ Ioc x y
  · rw [he,indicator_of_mem h]
  · rw [he,indicator_of_notMem h,ht h]
end

theorem active_program [CompactSpace L] [T2Space L] (D : C(L,Signals c T))
    (hD : ∀ k, ∀ᵐ t ∂time T, D k t ∈ (Inlet.directions p φ).carrier)
    (hoff : ∀ k, ∀ᵐ t ∂time T, t ∉ Ioc x y → D k t = 0) (hε : 0 < ε) :
    ∃ (m : ℕ) (P : Program L m) (e : Fin m → Rough.BoundaryData c)
      (G : C(L,Signals c T)),
      (∀ j, Generated p φ P.base j (e j)) ∧
      (∀ j, Continuous (fun z : L × ℝ => P.g z.1 j z.2)) ∧
      (∀ k, ActiveSum (P.data k) x y e (G k)) ∧
      ∀ k, ‖G k - D k‖ < ε := by
  obtain ⟨m,P,e,_,V,_,he,_,_,_,_,hc,hV,hd,hv⟩ :=
    program (q := p.v-p.u) (w := φ) D.continuous hD isOpen_univ
      (Eventually.of_forall fun _ => mem_univ _) hε
  refine ⟨m,P,e,⟨fun k => cut x y (V k),(cut_continuous _ _).comp hV⟩,he,?_,?_,?_⟩
  · exact fun j => by simpa only [iteratedDeriv_zero] using hc j 0
  · intro k
    refine (cut_ae x y (V k)).trans ?_
    filter_upwards [hv k] with t ht
    by_cases hi : t ∈ Ioc x y
    · rw [indicator_of_mem hi,indicator_of_mem hi]
      exact ht
    · rw [indicator_of_notMem hi,indicator_of_notMem hi]
  · intro k
    change ‖cut x y (V k) - D k‖ < ε
    rw [norm_sub_rev,← cut_eq (D k) (hoff k)]
    exact (cut_sub _ _ _ _).trans_lt (hd k)

end SingleControl.Cone.Passive
