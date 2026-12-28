module
public import SingleControl.TorusEvolutionPaths
public import SingleControl.TorusEvolutionLoad

/-! # The unit viscosity problem on a common interval -/

@[expose] public noncomputable section
namespace SingleControl.TorusEvolution
open Set MeasureTheory Filter FlowAnalysis ControlFoundations ControlFoundations.Registry
open Planar.Extras.TorusData
open scoped Topology
variable {ν T R : ℝ} {j m : ℕ}

open Planar.PeriodicData
open ControlFoundations.SobolevObservations (H forget)
attribute [local irreducible] TorusSobolev.HasOrder
variable {a b s t : ℝ}

variable {k : ℕ} {P : Type} [MetricSpace P]

theorem datum (x : Strong k) (f : Load (m-1) T) :
    Data m T (forget k x.val) (force f) := ⟨x.property,force_mem f,f.property⟩

theorem initial_tendsto {x : Strong k} {X : ℕ → Strong k} (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => hsNorm k (forget k (X n).val - forget k x.val)) atTop (𝓝 0) := by
  have ht := (tendsto_iff_dist_tendsto_zero.mp hx).const_mul period
  rw [mul_zero] at ht
  exact ht.congr fun n => (hs_dist _ _).symm

theorem unit_solution (hm : 1 ≤ m) (hj : j ≤ m) (hR : 0 < R) (hb : b ∈ Icc 0 R)
    (hs : 0 < b ∨ k = j)
    {x : P → Strong k} (hx : Continuous x) {f : P → Load (m-1) R} (hf : Continuous f) :
    ∃ (u : P → ℝ → L2) (v : P → Trace j b R) (w : P → Gradient j b R),
      Continuous v ∧ Continuous w ∧ ∀ p,
        Solution 1 R (forget k (x p).val) (force (f p)) (u p) ∧ Reads (u p) (v p) (w p) := by
  have hd (p : P) := datum (m := m) (x p) (f p)
  choose u hu using fun p => (lemma_A_1_ii_and_A_2 hm one_pos hR (hd p)).1
  have hr (p : P) : StrongOn j b R (u p) := by
    apply strong_solution hj one_pos hR hb (hd p) (hu p)
    rcases hs with h|rfl
    · exact Or.inl h
    exact Or.inr (SobolevNorm.memHs _ (x p).val)
  choose v w he using fun p => read_exists (hr p)
  have ht (p : P) (y : ℕ → P) (hy : Tendsto y atTop (𝓝 p)) :
      Tendsto (v ∘ y) atTop (𝓝 (v p)) ∧ Tendsto (w ∘ y) atTop (𝓝 (w p)) := by
    have h := data_stability (v := u ∘ y) (y := fun n => forget k (x (y n)).val)
      (g := fun n => force (f (y n))) hj one_pos hR hb hs (SobolevNorm.memHs _ (x p).val)
      (hd p) (hu p) (fun n => hd (y n)) (fun n => hu (y n))
      (fun n => SobolevNorm.memHs _ (x (y n)).val) (initial_tendsto ((hx.tendsto p).comp hy))
      (load_tendsto ((hf.tendsto p).comp hy))
    exact stability_paths (he p) (fun n => he (y n)) h
  exact ⟨u,v,w,continuous_iff_seqContinuous.mpr (fun _ p h => (ht p _ h).1),
    continuous_iff_seqContinuous.mpr (fun _ p h => (ht p _ h).2),
    fun p => ⟨hu p,he p⟩⟩

def multiply (a : ℝ) (x : Strong k) : Strong k :=
  ⟨a • x.val,velocity_mul a x.property⟩

theorem multiply_val (a : ℝ) (x : Strong k) :
    forget k (multiply a x).val = a • forget k x.val := (forget k).map_smul a _

theorem multiply_continuous {a : P → ℝ} {x : P → Strong k} (ha : Continuous a) (hx : Continuous x) :
    Continuous (fun p => multiply (a p) (x p)) :=
  (ha.smul (continuous_subtype_val.comp hx)).subtype_mk _

end SingleControl.TorusEvolution
