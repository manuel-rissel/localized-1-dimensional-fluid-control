module
public import SingleControl.JointExtensionAttains
public import SingleControl.MeshRealization

/-! # Joining single-input approximations across a silent instant -/

@[expose] public noncomputable section
namespace SingleControl.Reflection.Joint
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Reset
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ : ℝ → ℝ}
    {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
    {T a b η ε : ℝ} {A : L → ℝ → ℝ} {I J : Set ℝ} {G : C(L,Signals c T)}
    {n : ℕ} {S : Finset (Fin n)} {P : Fin n → BoundaryData c} {D : Fin n → L → ℝ → ℝ}
    {w : BoundaryData c}

open SingleControl.Mesh SingleControl.Cone.Passive
variable {d : ℝ}


def Predicts (dom : Domain Ω Γ) (Y : H Ω) (a b : ℝ) (x : Solenoidal Ω)
    (f : Drive Ω T) (α : ℝ → ℝ) (g : Signals c T) (z : Scalar Ω) : Prop :=
  ∀ {M : ℝ} {l : VelocityInterpolation Ω M} {u : V Ω T} {U : ℝ → H Ω} {x₀ : H Ω},
    Solution l 1 x₀ (fun t => α t • Y) f (wallSignal dom c T g) u U →
    U a = x.val → U b = (recover dom z).val

theorem predicts {x : Solenoidal Ω} {f : Drive Ω T} {α : ℝ → ℝ} {g : Signals c T}
    {z : Scalar Ω} (hY : ProfileLift p Y) (hc : Continuous α)
    (ha : 0 ≤ a) (hab : a ≤ b) (ht : b ≤ T)
    (hr : ReadsPart dom Y a b x f α g z) : Predicts dom Y a b x f α g z := by
  obtain ⟨f',g',hf,hg,hr⟩ := hr
  intro M l u U x₀ hs hx
  have hc' : Continuous (fun t => α (a+t)) := hc.comp (continuous_const.add continuous_id)
  obtain ⟨N,_,hv⟩ := hY.velocity dom hc' (b-a)
  have he : a+(b-a) ≤ T := (add_sub_cancel a b).le.trans ht
  obtain ⟨v,_,hu⟩ := hs.shift dom.isOpen ha he hv EventuallyEq.rfl hf (shift_arc dom ha he hg)
  rw [hx] at hu
  have h := hr.determines hY hc' (sub_nonneg.mpr hab) hu
  rwa [add_sub_cancel] at h

def Simulates (dom : Domain Ω Γ) (Y : H Ω) (φ : ℝ → ℝ) (a b : ℝ)
    (A : L → ℝ → ℝ) (G : C(L,Signals c T)) : Prop :=
  ∃ R : C(Data Ω T × L,Scalar Ω),
    (∀ x y, Predicts dom Y a b x.1 x.2 (A y) (G y) (R (x,y))) ∧
    ∀ {η ε : ℝ}, 0 < η → 0 < ε →
    ∀ {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
      (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)),
    ∃ B, Budget a b A B 0 η ∧ ∃ Z : C(K × L,Scalar Ω), ∀ k y,
      Acts dom c Y φ a b (F k) (B y) (X k) (Z (k,y)) ∧ ‖Z (k,y)-R ((X k,F k),y)‖ < ε

theorem Simulates.join [CompactSpace L] [T2Space L]
    (h : Simulates dom Y φ a b A G) (h' : Simulates dom Y φ b d A G)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbd : b ≤ d) : Simulates dom Y φ a d A G := by
  obtain ⟨R,hR,hr⟩ := h
  obtain ⟨V,hV,hv⟩ := h'
  let E : C(Data Ω T × L, Data Ω T × L) :=
    ⟨fun i => ((recover dom (R i),i.1.2),i.2),
      (((recover dom).continuous.comp R.continuous).prodMk
        continuous_fst.snd).prodMk continuous_snd⟩
  refine ⟨V.comp E,?_,?_⟩
  · intro x y M l u U x₀ hs hx
    exact hV (recover dom (R (x,y)),x.2) y hs (hR x y hs hx)
  intro η ε hη hε K _ _ _ X F
  let W : C(K × L,Scalar Ω) := ⟨fun i => R ((X i.1,F i.1),i.2),
    R.continuous.comp (((X.continuous.comp continuous_fst).prodMk
      (F.continuous.comp continuous_fst)).prodMk continuous_snd)⟩
  obtain ⟨δ,hδ,ht⟩ := restart dom V W F (half_pos hε)
  obtain ⟨B,hB,Z,hZ⟩ := hr (half_pos hη) hδ X F
  let X' : C(K × L,Solenoidal Ω) :=
    ⟨fun i => recover dom (Z i),(recover dom).continuous.comp Z.continuous⟩
  let F' := F.comp (ContinuousMap.fst : C(K × L,K))
  obtain ⟨B',hB',Z',hZ'⟩ := hv (half_pos hη) (half_pos hε) X' F'
  have hu : Supported a b B := hB.program
  have hu' : Supported b d B' := hB'.program
  have hj := hB.join hB' ha hab hbd
  rw [add_zero,add_halves] at hj
  refine ⟨B+B',hj,⟨fun i => Z' (i,i.2),Z'.continuous.comp
    (continuous_id.prodMk continuous_snd)⟩,?_⟩
  intro k y
  refine ⟨hu.chain hu' hab hbd (hZ k y).1 (hZ' (k,y) y).1,?_⟩
  have h₁ := ht k y (Z (k,y)) (hZ k y).2
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add (hZ' (k,y) y).2 h₁).trans_eq (add_halves _))

theorem Simulates.full [CompactSpace K] [T2Space K]
    (h : Simulates dom Y φ 0 T A G) (hY : ProfileLift p Y) (ht : 0 < T)
    (ha : Cone.Background T T I A) (hη : 0 < η) (hε : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) :
    ∃ B, Realizes dom Y φ X F A G B η ε := by
  obtain ⟨R,hR,hr⟩ := h
  obtain ⟨B,hB,Z,hZ⟩ := hr (half_pos hη) hε X F
  obtain ⟨⟨J,hJ⟩,h₁,h₂⟩ := hB.full ht ha
  refine ⟨B,⟨J,hJ⟩,fun y => (h₁ y).trans (add_zero _),
    fun y t => (h₂ y t).trans_lt (half_lt_self hη),?_⟩
  rintro k y g hg z q ⟨M,l,v,U,hU,hu⟩ ⟨M',l',v',W,hW,hw⟩
  have hc := (hJ.valid y).smooth.continuous
  have hr' := run_of_solution dom hY hc (F := ⇑(F k)) EventuallyEq.rfl hg (x := X k) hU
  have hu₀ : U 0 = (X k).val := by
    obtain ⟨_,_,_,_,ht'⟩ := hU.2
    exact Path.initial ht'
  have hw₀ : W 0 = (X k).val := by
    obtain ⟨_,_,_,_,ht'⟩ := hW.2
    exact Path.initial ht'
  have he : z = Z (k,y) := (reconstruction dom.curl_bijective).injective
    (val_injective dom.isOpen (hu.symm.trans ((hZ k y).1 U hr' hu₀)))
  have he' : q = R ((X k,F k),y) := (reconstruction dom.curl_bijective).injective
    (val_injective dom.isOpen (hw.symm.trans (hR (X k,F k) y hW hw₀)))
  rw [he,he']
  exact (hZ k y).2


end SingleControl.Reflection.Joint
