module
public import SingleControl.JointExtensionBuild
public import SingleControl.ListCutoff

/-! # Binary alternation realizes the union of the finite families -/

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

open SingleControl.Pulse.Cartesian SingleControl.Calibration
variable {M : ℝ}

variable {s : ℝ} {W : Fin n → ℕ → ℝ → ℝ} {C : ℝ}


theorem programs [CompactSpace L] [T2Space L]
    {q r : ℕ → ℝ → ℝ} {j : Fin n} (hj : j ∉ S)
    (hl : Attains dom Y φ w P {j}) (hu : Attains dom Y φ w P S)
    (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ)
    (hA : Cone.Background T T I A) (hD : ∀ j, Cone.Background T T I (D j))
    (hq : Weight T C q) (hr : Weight T C r)
    (hqr : ∀ m, Disjoint (tsupport (q m)) (tsupport (r m)))
    (hs : s ∈ Ioo 0 T) (hi : I ⊆ Ioo 0 s) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ y t, ‖A y t‖ ≤ M) ∧
      ∀ m, Nonempty (Program dom Y φ w P (insert j S) T s M A D (masks j q r) m) := by
  obtain ⟨M,hM,hb⟩ := bounded_all hA
  obtain ⟨R,_,hd⟩ := bound_many hD
  let K := max (M+1) (R*C)
  have hK : M ≤ K := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  refine ⟨K,hM.trans hK,fun y t => (hb y t).trans hK,?_⟩
  intro m
  have hv : Disjoint (active I (q m)) (active I (r m)) :=
    (hqr m).mono inter_subset_right inter_subset_right
  obtain ⟨Q,hQ⟩ := partition (active_compact hA.compact _) (active_compact hA.compact _)
    hv (hs.1.trans hs.2)
  obtain ⟨J,B,hB,hk,hJ,he,hp,hg,hz⟩ :=
    SingleControl.Joint.cutoff (hs.1.trans hs.2) hs Q (scale_pos m) hA hi hb
  exact make hj hl hu hY hφ hA hD hq hr hs hi hQ hB hk hJ he hp hg
    (fun y t => (hz y t).trans (le_max_left _ _))
    (fun i y t => (mul_le_mul_of_nonneg_right (hd i y t) hq.nonneg).trans (le_max_right _ _))

theorem Attains.insert {j : Fin n} (hj : j ∉ S)
    (hl : Attains dom Y φ w P {j}) (hu : Attains dom Y φ w P S)
    (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ) : Attains dom Y φ w P (insert j S) := by
  intro T η ε ht hη hε K L _ _ _ _ _ _ X F A D I hA hD G hg
  have hi := hA.inner
  rw [sub_self] at hi
  obtain ⟨a,s,ha,has,hs,hj'⟩ := Cone.Passive.compact_window ht hA.compact hi
  have hu' : I ⊆ Ioo 0 s := hj'.trans (Ioo_subset_Ioo ha.le le_rfl)
  obtain ⟨q,r,C,hq,hr,hqr⟩ := weights ht
  obtain ⟨M,hM,hB,h⟩ := programs hj hl hu hY hφ hA hD hq hr hqr ⟨ha.trans has,hs⟩ hu'
  exact realize (fun m => (h m).some) hY ⟨ha.trans has,hs⟩ hM hA hD hu' hB
    (pair_weight j hq hr) hg hη hε X F

theorem finite (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ) (hw : ⇑w =ᵐ[Cone.Inlet.ds c] φ)
    (hu : ∀ j, Attains dom Y φ w P {j}) : Attains dom Y φ w P S := by
  induction S using Finset.induction_on with
  | empty => exact empty hY hw
  | @insert j S hj ih => exact Attains.insert hj (hu j) ih hY hφ


end SingleControl.Reflection.Joint
