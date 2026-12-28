module
public import SingleControl.Theorems.ScalesFields

/-! # Corollary 5.5 in the torus velocity quotient -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Scales
open Set Filter
open FlowAnalysis ControlFoundations Planar.TorusCriterion
open RealSmoothSobolev (SmoothField realize)
open TorusSobolev (Sobolev)
open PhysicalObservations (strong mem_strong_iff)
open SmoothCurlSeparation (lifted)
open Planar.Interior.Shifts (disk disk_nonempty)
open SingleControl.InteriorBridge.Scales (Annuli FiniteRank Many Streams torus_rank)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
local notation "P" => (ℝ × ℝ)

variable {m : ℕ} {H : Submodule ℝ SmoothField}

/-- Finite rank in the actual Sobolev quotient on some interior chart disk. -/
def TorusRank (m : ℕ) (E : Submodule ℝ (Sobolev (m:ℝ))) : Prop :=
  ∃ O p ρ, Flat O ∧ 0 < ρ ∧ closure (disk p ρ) ⊆ O ∧
    FiniteDimensional ℝ (Submodule.span ℝ
      (Set.range fun f : Tests (disk p ρ) => E.mkQ (realize m (testField f))))

/-- At this centre, choose a tail lying in an injective disk and test the
rank of its velocity classes. The cutoff and dimension may depend on the centre. -/
def Good (m : ℕ) (E : Submodule ℝ (Sobolev (m:ℝ))) (a : Annuli) (q : Registry.Torus) : Prop :=
  ∃ N : ℕ, (∀ i ≥ N, 2 * a.R i < 1) ∧
    FiniteDimensional ℝ (Submodule.span ℝ
      ((fun i => E.mkQ (realize m (torusField a q i))) '' Ici N))

/-- Nonmeagreness is measured in the topology of the entire physical torus. -/
def TorusMany (m : ℕ) (E : Submodule ℝ (Sobolev (m:ℝ))) (a : Annuli) : Prop :=
  ¬ IsMeagre {q | Good m E a q}

theorem torus_test_iff (hm : m ≤ 1) (E : Submodule ℝ (Sobolev (m:ℝ)))
    {O D : Set P} (ho : Flat O) (hd : D ⊆ O) :
    FiniteDimensional ℝ (Submodule.span ℝ
      ((chartSpace O (lifted E hm)).mkQ '' Streams D)) ↔
    FiniteDimensional ℝ (Submodule.span ℝ
      (Set.range fun f : Tests D => E.mkQ (realize m (testField f)))) := by
  rw [← test_image,← image_univ]
  apply rank_iff (torusPairs O) _ _ (torus_kernel hm E O)
    (fun f : Tests D => LocalizedBoundary.Extension.field f.val) testField
  exact fun f _ => testField_rep ho hd f

theorem torus_rank_iff (hm : m ≤ 1) (E : Submodule ℝ (Sobolev (m:ℝ))) :
    (∃ O, Flat O ∧ O.Nonempty ∧ FiniteRank O (chartSpace O (lifted E hm))) ↔ TorusRank m E := by
  constructor
  · rintro ⟨O,ho,_,p,ρ,hρ,hD,h⟩
    exact ⟨O,p,ρ,ho,hρ,hD,(torus_test_iff hm E ho (subset_closure.trans hD)).mp h⟩
  · rintro ⟨O,p,ρ,ho,hρ,hD,h⟩
    exact ⟨O,ho,(disk_nonempty p hρ).mono (subset_closure.trans hD),p,ρ,hρ,hD,
      (torus_test_iff hm E ho (subset_closure.trans hD)).mpr h⟩

theorem safe_torus (a : Annuli) : ∀ᶠ i in atTop, 2 * a.R i < 1 := by
  filter_upwards [a.small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi
  linarith

theorem torus_good_iff (hm : m ≤ 1) (E : Submodule ℝ (Sobolev (m:ℝ))) (a : Annuli)
    {O : Set P} (ho : Flat O) {y : P} (hy : y ∈ O) :
    InteriorBridge.Scales.Tail ((chartSpace O (lifted E hm)).mkQ ∘ a.field y) ↔
      Good m E a (centre y) := by
  refine (tail_iff (torusPairs O) _ _ (torus_kernel hm E O) (a.field y)
    (torusField a (centre y)) ?_).trans (tail_iff_safe _ (safe_torus a))
  filter_upwards [fits a ho.isOpen hy] with i hi
  exact torusField_rep a ho y i (subset_closure.trans hi)

theorem torus_many_iff (hm : m ≤ 1) (E : Submodule ℝ (Sobolev (m:ℝ))) (a : Annuli) :
    TorusMany m E a ↔ ∃ p : P, Many (disk p (1/4)) (chartSpace (disk p (1/4)) (lifted E hm)) a := by
  rw [TorusMany,nonmeagre_chart_iff]
  refine exists_congr fun p => ?_
  unfold Many
  apply iff_of_eq
  congr 2
  ext y
  refine and_congr_right fun hy => ?_
  exact (torus_good_iff hm E a (TorusStress.flat p (by norm_num) (by norm_num)) hy).symm

/-- Under saturation all annular classes vanish, even before discarding
any initial, possibly non-injective periodizations. -/
theorem torus_zero (hm : m ≤ 1) (k : Energy.Forcing) (hH : H ≤ (strong m).comap (realize m))
    (h : Energy.Torus.Local m (Energy.Torus.space m k H)) (a : Annuli)
    (q : Registry.Torus) (i : ℕ) :
    (Energy.Torus.space m k H).mkQ (realize m (torusField a q i)) = 0 := by
  obtain ⟨_,hc,hs⟩ := Energy.Torus.admissible_space m k H
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  apply Energy.Torus.local_sources hm hc hs (Energy.Torus.mean_zero (k := k) hH) h
  rw [mem_strong_iff]
  exact ⟨_,wrap_sol _,wrap_mean _,rfl⟩

/-- The two rank criteria, including the unrestricted global set of centres. -/
theorem torus (hm : m ≤ 1) (k : Energy.Forcing) (hH : H ≤ (strong m).comap (realize m))
    (a : Annuli) :
    let E := Energy.Torus.space m k H
    (Energy.Torus.Local m E ↔ TorusRank m E) ∧
    (Energy.Torus.Local m E ↔ TorusMany m E a) := by
  let E := Energy.Torus.space m k H
  have ho (p : P) : Flat (disk p (1/4)) := TorusStress.flat p (by norm_num) (by norm_num)
  have hn (p : P) : (disk p (1/4)).Nonempty := disk_nonempty p (by norm_num)
  constructor
  · rw [← torus_rank_iff hm]
    refine ⟨fun h => ⟨_,ho 0,hn 0,(torus_rank hm k hH (ho 0) (hn 0) a).1.mp h⟩,?_⟩
    rintro ⟨O,hO,hN,h⟩
    exact (torus_rank hm k hH hO hN a).1.mpr h
  · rw [torus_many_iff hm]
    refine ⟨fun h => ⟨0,(torus_rank hm k hH (ho 0) (hn 0) a).2.mp h⟩,?_⟩
    rintro ⟨p,h⟩
    exact (torus_rank hm k hH (ho p) (hn p) a).2.mpr h

end SingleControl.Theorems.Scales
