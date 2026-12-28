module
public import SingleControl.JointExtensionUniform

/-! # Constructing approximations from two independently attainable groups -/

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


def masks (j : Fin n) (q r : ℕ → ℝ → ℝ) (i : Fin n) := if i = j then q else r

def active (I : Set ℝ) (q : ℝ → ℝ) := I ∩ tsupport q

theorem active_compact (hi : IsCompact I) (q : ℝ → ℝ) : IsCompact (active I q) :=
  hi.inter_right (isClosed_tsupport q)

theorem active_off (ha : Cone.Background T T I A) {t : ℝ} {q : ℝ → ℝ}
    (h : t ∉ active I q) (y : L) : (A y * q) t = 0 :=
  image_eq_zero_of_notMem_tsupport (fun ht =>
    h ⟨ha.common y (tsupport_mul_subset_left ht),tsupport_mul_subset_right ht⟩)

theorem bounded_all [CompactSpace L] (ha : Cone.Background T T I A) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y t, ‖A y t‖ ≤ R := by
  have hc : Continuous (fun z : L × ℝ => A z.1 z.2) := by
    simpa only [iteratedDeriv_zero] using ha.joint 0
  obtain ⟨R,hR⟩ := (isCompact_univ.prod ha.compact).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 R,le_max_left _ _,fun y t => ?_⟩
  by_cases ht : t ∈ I
  · exact (hR (y,t) ⟨mem_univ _,ht⟩).trans (le_max_right _ _)
  rw [image_eq_zero_of_notMem_tsupport (fun h => ht (ha.common y h)),norm_zero]
  exact le_max_left _ _

theorem bound_many [CompactSpace L] (hd : ∀ j, Cone.Background T T I (D j)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ j y t, ‖D j y t‖ ≤ R := by
  choose B hb hu using fun j => bounded_all (hd j)
  exact ⟨∑ j, B j,Finset.sum_nonneg (fun j _ => hb j),fun j y t => (hu j y t).trans
    (Finset.single_le_sum (fun i _ => hb i) (Finset.mem_univ j))⟩

theorem enlarge {R : Set ℝ} (ha : Cone.Background T T I A) (hc : IsCompact R)
    (hi : I ⊆ R) (hr : R ⊆ Ioo 0 T) : Cone.Background T T R A :=
  background (fun y => (ha.valid y).smooth) hc hr
    (fun y => (ha.common y).trans hi) ha.joint

theorem modulate {R : Set ℝ} (ha : Cone.Background T T I A) (hc : IsCompact R)
    {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (hi : active I q ⊆ R) (hr : R ⊆ Ioo 0 T) :
    Cone.Background T T R (fun y => A y * q) := by
  have hh : Clock.SmoothFamily A := ⟨fun y => (ha.valid y).smooth,ha.joint⟩
  have hu := hh.mult hq
  exact background hu.1 hc hr
    (fun y => (subset_inter (tsupport_mul_subset_left.trans (ha.common y))
      tsupport_mul_subset_right).trans hi) hu.2

variable {q r : ℕ → ℝ → ℝ} {j : Fin n} {m : ℕ} {B : L → ℝ → ℝ}

theorem staggered (j : Fin n) (m : ℕ) (hq : Weight T C q) (hr : Weight T C r)
    (hA : Cone.Background T T I A) (hD : ∀ j, Cone.Background T T I (D j))
    (hs : s < T) (hi : I ⊆ Ioo 0 s) (hB : Cone.Background T T J B) (hk : J ⊆ Ioo 0 s) :
    let U := J ∪ (active I (q m) ∪ active I (r m))
    U ⊆ Ioo 0 s ∧ Cone.Background T T U B ∧
      ∀ i, Cone.Background T T U (stagger D (masks j q r) m i) := by
  let U := J ∪ (active I (q m) ∪ active I (r m))
  have hc : IsCompact U := hB.compact.union ((active_compact hA.compact _).union
    (active_compact hA.compact _))
  have hu : U ⊆ Ioo 0 s := union_subset hk (union_subset (inter_subset_left.trans hi)
    (inter_subset_left.trans hi))
  have ht := hu.trans (Ioo_subset_Ioo (le_refl _) hs.le)
  refine ⟨hu,enlarge hB hc subset_union_left ht,fun i => ?_⟩
  change Cone.Background T T U (fun y => D i y * masks j q r i m)
  by_cases h : i = j
  · simpa only [masks,ite_eq_left h] using modulate (hD i) hc (hq.smooth m)
      (subset_union_left.trans subset_union_right) ht
  simpa only [masks,ite_eq_right h] using modulate (hD i) hc (hr.smooth m)
    (subset_union_right.trans subset_union_right) ht

theorem pair_weight (j : Fin n) (hq : Weight T C q) (hr : Weight T C r) (i : Fin n) :
    Weight T C (masks j q r i) := by
  unfold masks
  split <;> assumption

theorem make [CompactSpace L] [T2Space L]
    (hj : j ∉ S) (hl : Attains dom Y φ w P {j}) (hu : Attains dom Y φ w P S)
    (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ) (hA : Cone.Background T T I A)
    (hD : ∀ j, Cone.Background T T I (D j)) (hq : Weight T C q) (hr : Weight T C r)
    (hs : s ∈ Ioo 0 T) (hi : I ⊆ Ioo 0 s)
    {Q : Finset ℝ} (ht : Partition (active I (q m)) (active I (r m)) 0 T Q)
    (hB : Cone.Background T T J B) (hk : J ⊆ Ioo 0 s) (hQ : Disjoint J (Q : Set ℝ))
    (he : ∀ y, Pulse.primitive (B y) T = Pulse.primitive (A y) T)
    (hp : ∀ y t, |Pulse.primitive (B y) t - Pulse.primitive (A y) t| < scale m)
    (hd : ∀ y, (∫ t in Icc 0 T, ‖B y t - A y t‖^2) ≤ scale m)
    (hb : ∀ y t, ‖B y t‖ ≤ M)
    (hz : ∀ i y t, ‖D i y t‖ * C ≤ M) :
    Nonempty (Program dom Y φ w P (insert j S) T s M A D (masks j q r) m) := by
  obtain ⟨hi',hB',hD'⟩ := staggered j m hq hr hA hD hs.2 hi hB hk
  obtain ⟨H,hH⟩ := signals w (insert j S) P hB' hD'
  refine ⟨⟨_,B,H,hB',hD',hH,hi',he,hp,hd,hb,?_,?_⟩⟩
  · intro i y t
    rw [stagger,Pi.mul_apply,norm_mul]
    exact (mul_le_mul_of_nonneg_left ((pair_weight j hq hr i).bound m t)
      (norm_nonneg _)).trans (hz _ _ _)
  refine ht.simulate hj hl hu hY hφ hH hB' hD' ?_ ?_ le_rfl le_rfl
    (fun h => (hi' h).1.false) (fun h => hs.2.not_ge (hi' h).2.le)
    (disjoint_union_left.mpr ⟨hQ,ht.avoid.symm⟩)
  · intro y t h
    simpa only [stagger,masks,ite_true] using active_off (hD j) h y
  · intro i hi y t h
    have h' : i ≠ j := fun he => hj (he ▸ hi)
    simpa only [stagger,masks,ite_eq_right h'] using active_off (hD i) h y


end SingleControl.Reflection.Joint
