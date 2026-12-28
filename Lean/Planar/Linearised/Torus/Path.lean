module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Extras.TorusCurl
public import Planar.Linearised.Restart
public import FlowAnalysis.GlobalVectorCalculus

/-! # The gradient of the prescribed vorticity on the physical torus

Spatial derivatives are taken before descent. In particular the choice
of a representative of a quotient point is never differentiated.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open scoped Topology ComplexConjugate

variable {S : ℝ} {Y : ℝ → C(Torus, Plane)}
set_option maxHeartbeats 1500000

/-- Smoothness of the periodic lift up to both endpoints. Values outside
the time interval do not enter the condition. -/
def SmoothPath (S : ℝ) (Y : ℝ → C(Torus, Plane)) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Plane => lift (Y p.1) p.2) (Icc 0 S ×ˢ univ)

theorem SmoothPath.slice (h : SmoothPath S Y) (t : Time S) : IsSmooth (Y t) := by
  apply contDiffOn_univ.mp
  exact h.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ _⟩)

private theorem partial_smooth (f : ℝ → Plane → ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (Icc 0 S ×ˢ univ))
    (d : Plane) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Plane => fderiv ℝ (f p.1) p.2 d)
      (Icc 0 S ×ˢ univ) := by
  let A : Set (ℝ × Plane) := Icc 0 S ×ˢ univ
  have h : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry (fun p : ℝ × Plane => f p.1)) (A ×ˢ univ) :=
    hf.comp (contDiff_fst.fst.prodMk contDiff_snd).contDiffOn (fun p hp => ⟨hp.1.1,hp.2⟩)
  intro p hp
  have hd := (h (p,p.2) ⟨hp,mem_univ _⟩).fderivWithin_apply
    (g := Prod.snd) (k := fun _ => d)
    (m := (⊤ : ℕ∞)) contDiffWithinAt_snd contDiffWithinAt_const uniqueDiffOn_univ
    (by simp) hp (fun _ _ => mem_univ _)
  simpa only [fderivWithin_univ] using hd

private theorem open_quotient : IsOpenMap toTorus := by
  have ho : IsOpenMap (fun x : ℝ => (x : AddCircle period)) :=
    QuotientAddGroup.isOpenMap_coe
  exact Homeomorph.finTwoArrow.symm.isOpenMap.comp (ho.prodMap ho)

private theorem descends {f : Plane → ℝ} (hf : ∀ x y, toTorus x = toTorus y → f x = f y)
    (d : Plane) {x y : Plane} (h : toTorus x = toTorus y) :
    fderiv ℝ f x d = fderiv ℝ f y d := by
  have hq (a b : Plane) : toTorus (a+b) = toTorus a + toTorus b := by
    funext i
    fin_cases i
    · exact AddCircle.coe_add period a.1 b.1
    · exact AddCircle.coe_add period a.2 b.2
  have he : (fun z => f (z+x)) = fun z => f (z+y) := by
    funext z
    exact hf _ _ (by rw [hq, hq, h])
  have ht := congrArg (fun g : Plane → ℝ => fderiv ℝ g 0 d) he
  simpa only [fderiv_comp_add_right, zero_add] using ht

theorem curl_descends (v : C(Torus, Plane)) {x y : Plane} (h : toTorus x = toTorus y) :
    planarCurl (lift v) x = planarCurl (lift v) y := by
  exact congrArg₂ (· - ·)
    (descends (f := fun z => (v (toTorus z)).2) (fun _ _ he => by rw [he]) (1,0) h)
    (descends (f := fun z => (v (toTorus z)).1) (fun _ _ he => by rw [he]) (0,1) h)

private theorem repr_eq (q : Torus) : toTorus (representative q) = q := by
  funext i
  fin_cases i <;> exact Quotient.out_eq _

/-- All spatial coordinates of the physical gradient of curl Y. -/
def curlGradient (Y : ℝ → C(Torus, Plane)) (t : ℝ) (i : Fin 2) (q : Torus) : ℝ :=
  fderiv ℝ (planarCurl (lift (Y t))) (representative q) (direction i)

theorem curlGradient_lift (Y : ℝ → C(Torus, Plane)) (t : ℝ) (i : Fin 2) (x : Plane) :
    curlGradient Y t i (toTorus x) =
    fderiv ℝ (planarCurl (lift (Y t))) x (direction i) :=
  descends (fun _ _ => curl_descends (Y t)) (direction i) (repr_eq _)

theorem curlGradient_continuous (h : SmoothPath S Y) (i : Fin 2) :
    Continuous (fun p : Time S × Torus => curlGradient Y p.1 i p.2) := by
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (fun t => planarCurl (lift (Y t))))
      (Icc 0 S ×ˢ univ) :=
    (partial_smooth (fun t x => (lift (Y t) x).2) h.snd (1,0)).sub
      (partial_smooth (fun t x => (lift (Y t) x).1) h.fst (0,1))
  have hd := (partial_smooth _ hc (direction i)).continuousOn
  have hq : Topology.IsQuotientMap (Prod.map (id : Time S → Time S) toTorus) := by
    have hi : IsOpenMap (id : Time S → Time S) := (Homeomorph.refl _).isOpenMap
    apply (hi.prodMap open_quotient).isQuotientMap
    · exact continuous_id.prodMap (PeriodGeometry.toTorus_continuous period)
    · rintro ⟨t,q⟩
      obtain ⟨x,rfl⟩ := PeriodGeometry.toTorus_surjective period q
      exact ⟨(t,x),rfl⟩
  apply hq.continuous_iff.mpr
  exact (hd.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun p => ⟨p.1.property,mem_univ _⟩)).congr (fun p => (curlGradient_lift Y p.1 i p.2).symm)

def coefficient (h : SmoothPath S Y) (i : Fin 2) : C(Time S, C(Torus, ℝ)) :=
  (⟨_, curlGradient_continuous h i⟩ : C(Time S × Torus, ℝ)).curry

/-- Use the real curl, complexified only to match the weak tests in the
physical velocity registry. -/
theorem curl_test {v : C(Torus, Plane)} (hv : IsSmooth v) :
    ∃ φ : C(Torus, ℂ), (fun x => φ (toTorus x)) =
      fun x => (planarCurl (lift v) x : ℂ) := by
  let φ := fun q => (planarCurl (lift v) (representative q) : ℂ)
  have he : (φ ∘ toTorus) = fun x => (planarCurl (lift v) x : ℂ) :=
    funext fun x => congrArg Complex.ofReal (curl_descends v (repr_eq (toTorus x)))
  have hc : Continuous φ := by
    apply (open_quotient.isQuotientMap (PeriodGeometry.toTorus_continuous period)
      (PeriodGeometry.toTorus_surjective period)).continuous_iff.mpr
    rw [he]
    exact Complex.continuous_ofReal.comp (planarCurl_contDiff hv).continuous
  exact ⟨⟨φ,hc⟩, he⟩

end Planar.Linearised.Periodic
