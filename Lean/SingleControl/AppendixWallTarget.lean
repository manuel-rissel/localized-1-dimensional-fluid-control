module
public import SingleControl.AppendixWallTime
public import SingleControl.AppendixWallEndpoint

/-! # Effective wall loading and strong target for arbitrary smooth profiles -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

variable {L δ K T b x y M : ℝ} {Ω A E Γ : Set Plane} {m : ℕ}
  {f : Frame L} {Y : Plane → Plane} {φ : Fin m → ℝ → ℝ}
  {S : Type} [TopologicalSpace S] {F : S → Load Ω T} {I : S → Inputs Ω T}
  {l : VelocityInterpolation Ω K} {w : S → V Ω T} {U : S → ℝ → H Ω}

variable {P : Type} [TopologicalSpace P] {B : Program P m} {π : S → P}

theorem effective (D : Fin m → Scalar Ω →L[ℝ] ℝ) (hπ : Continuous π)
    (hg : ∀ j, Continuous (fun z : P × ℝ => B.g z.1 j z.2))
    (hoff : ∀ p j t, t ∉ Ioc x y → B.g p j t = 0) (T : ℝ) :
    ∃ G : S → Load Ω T, Continuous G ∧ ∀ k, Effective (B.data (π k)) D x y (G k) := by
  let R := fun k t => ∑ j, B.g (π k) j t • (D j).comp (curl Ω)
  have hc : Continuous (fun z : S × ℝ => R z.1 z.2) :=
    continuous_finsetSum _ fun j _ => ((hg j).comp
      ((hπ.comp continuous_fst).prodMk continuous_snd)).smul continuous_const
  refine (time_sample (g := R) T hc).elim ?_
  intro G hG
  refine ⟨G,hG.1,fun k => ?_⟩
  filter_upwards [hG.2 k] with t ht
  intro w
  rw [ht,Pulse.Cartesian.wallLoad]
  by_cases hm : t ∈ Ioc x y
  · rw [indicator_of_mem hm]
    simp only [R,sum_apply,smul_apply,
      ContinuousLinearMap.comp_apply,Program.data]
  rw [indicator_of_notMem hm,show R k t = 0 from Finset.sum_eq_zero
    (fun j _ => by rw [hoff _ _ _ hm,zero_smul])]
  rfl

theorem free_effective {I : Inputs Ω T} {G : Load Ω T}
    {d : ListData m} {D : Fin m → Scalar Ω →L[ℝ] ℝ}
    (ha : I.Admissible b M) (he : Effective d D x y G) (hb : 0 ≤ b) (hy : y < b)
    (w : V Ω T) : BodyOnly b (I.F + G + I.B w) I.body := by
  rw [add_right_comm]
  have hs := Icc_subset_Icc_left (b := T) hb
  filter_upwards [ha.free w,ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset hs he,ae_restrict_of_ae_restrict_of_subset hs
      (Lp.coeFn_add (I.F+I.B w) G)] with t ht hi hh hr
  have h₀ : G t = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    rw [hh,Pulse.Cartesian.wallLoad,indicator_of_notMem
      (show t ∉ Ioc x y from fun h => (hy.trans_le hi.1).not_ge h.2)]
    rfl
  rw [hr,Pi.add_apply,ht,h₀,add_zero]

theorem targets {I : S → Inputs (interior A) T}
    (tube : Tube f A E δ) (dom : Domain (interior A) Γ) (l : VelocityInterpolation (interior A) K)
    (hy : ContDiff ℝ ∞ Y) (hφ : ∀ j, ContDiff ℝ ∞ (φ j))
    (hper : ∀ j, Function.Periodic (φ j) L)
    (hπ : Continuous π) (hg : ∀ j, Continuous (fun z : P × ℝ => B.g z.1 j z.2))
    (hoff : ∀ p j t, t ∉ Ioc x y → B.g p j t = 0)
    (hs : Solvable f A Y B.base φ δ) (hi : Inputs.Family I)
    (ha : ∀ k, (I k).Admissible b M) (hb : 0 < b) (ht : b < T) (he : y < b) :
    ∃ z : S → X (interior A), Continuous z ∧
      ∀ k, Target tube Y φ (B.data (π k)) x y l (I k) (z k) := by
  choose D hD using fun j => (tube.response_functional dom hy hφ hper hs j).exists
  refine (effective D hπ hg hoff T).elim ?_
  intro G hG
  refine (continuous_endpoint dom l hi ha (hi.load.add hG.1) hb ht
    (fun k => free_effective (ha k) (hG.2 k) hb.le he)).elim ?_
  intro z hz
  refine ⟨z,hz.1,fun k => ?_⟩
  obtain ⟨w,U,hp,hu⟩ := hz.2 k
  exact ⟨D,G k,w,U,hD,hG.2 k,hp,hu⟩

end SingleControl.AppendixWall
