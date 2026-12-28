module
public import SingleControl.PulseRestartJoin

/-! # Nonlinear evolution between arbitrary successive transports -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.AppendixWall SingleControl.Mesh
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {v : H1 Ω} {s : Switched.Stream}
  {a b T K C : ℝ} {l : VelocityInterpolation Ω K} {D : Load Ω T}
  {F : ℝ → H Ω} {α : ℝ → ℝ} {g : ℝ → Plane → ℝ}
  {M : ℝ → Scalar Ω →L[ℝ] H Ω} {x y : Scalar Ω} {n : ℕ}


/-- Construct all intervals in order. No estimate uniform in the number
of transports, nor a bound on the maps, is needed for existence. -/
theorem Data.ordered (d : Data dom s v T F α g D M) (l : VelocityInterpolation Ω K)
    (τ m : Fin n → ℝ) (Q : Fin n → Scalar Ω → Scalar Ω)
    (ha : 0 ≤ a) (hat : a < T) (hp : StrictMono τ)
    (hI : ∀ i, a ≤ m i ∧ m i < τ i ∧ τ i < T)
    (hj : ∀ i j, i < j → τ i ≤ m j) (x : Scalar Ω) :
    ∃ w r y, w a = x ∧
      Balance l D M a (jet dom w) (value dom w) (recover dom x) (recover dom y) τ (kick dom Q r) ∧
      ∀ i, Link dom s F α g w a (m i) (τ i) (r i) (Q i) := by
  induction n generalizing a x with
  | zero =>
    obtain ⟨z,R,u,h⟩ := d.solve ha hat le_rfl x
    have e := d.interval ha le_rfl h l
    refine ⟨fun t => z (t-a),Fin.elim0,z (T-a),?_,
      ⟨e.graph,e.load,e.start,e.finish,e.tangent,e.agrees,?_⟩,fun i => Fin.elim0 i⟩
    · change z (a-a) = x
      rw [sub_self]
      exact Planar.WallData.Solution.initial h
    · intro t ht w
      simpa using e.equation t ht w
  | succ n ih =>
    have ht := (hI 0).2.2
    have h₀ := (hI 0).1.trans_lt (hI 0).2.1
    obtain ⟨z,R,u,h⟩ := d.solve ha h₀ ht.le x
    let y := z (τ 0 - a)
    obtain ⟨w,r,b,hw,hr,hs⟩ := ih (fun i => τ i.succ) (fun i => m i.succ)
      (fun i => Q i.succ) (ha.trans h₀.le) ht
      (fun i j hij => hp (Fin.succ_lt_succ_iff.mpr hij))
      (fun i => ⟨hj 0 _ (Fin.succ_pos i),(hI i.succ).2⟩)
      (fun i j hij => hj _ _ (Fin.succ_lt_succ_iff.mpr hij)) (Q 0 y)
    let r' : Fin (n+1) → Scalar Ω := Fin.cons y r
    refine ⟨graft (τ 0) (fun t => z (t-a)) w,r',b,?_,?_,?_⟩
    · rw [graft_left h₀,sub_self]
      exact Planar.WallData.Solution.initial h
    · exact join hp h₀ ht (d.interval ha ht.le h l) hr
    intro i
    cases i using Fin.cases with
    | zero =>
      exact ⟨(graft_right le_rfl).trans hw,a,x,z,R,u,le_rfl,(hI 0).1,h₀,h,rfl,
        fun t ht => graft_left ht.2⟩
    | succ i =>
      obtain ⟨hw',c,x',z',R',u',hc,hc',hc'',e,he,hz⟩ := hs i
      refine ⟨(graft_right (hp (Fin.succ_pos i)).le).trans hw',c,x',z',R',u',
        h₀.le.trans hc,hc',hc'',e,he,?_⟩
      exact fun t ht => (graft_right (hc.trans ht.1)).trans (hz ht)

end SingleControl.PulseRestart
