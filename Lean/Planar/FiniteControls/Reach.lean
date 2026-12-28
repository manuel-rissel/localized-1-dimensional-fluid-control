module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedReach

/-!
# Compactly supported coefficients for a finite family of torus controls

Adapted from ControlFoundations.ForcedReach (Apache-2.0). This version permits any
finite index type, including the empty family. Each coefficient is an
independent smooth function of time. The prescribed force is unchanged
through every concatenation.
-/

@[expose] public noncomputable section
namespace Planar.FiniteControls

open Set ControlFoundations ControlFoundations.Registry ControlFoundations.WeakGluing
open ControlFoundations.ForcedEvolution
open ControlFoundations.ForcedReach (FreeEndpoint)
open ControlFoundations.PhysicalObservations (realization)
variable {ι : Type} [Fintype ι]

def Signals (T : ℝ) (c : ι → ℝ → ℝ) : Prop :=
  ∀ i, ContDiff ℝ (⊤ : ℕ∞) (c i) ∧ HasCompactSupport (c i) ∧
    tsupport (c i) ⊆ Ioo 0 T

def total (f : ℝ → L2) (G : ι → C(Torus,Plane)) (c : ι → ℝ → ℝ) (t : ℝ) : L2 :=
  f t + ∑ i, c i t • toL2 (G i)

def translate (S : ℝ) (c : ι → ℝ → ℝ) : ι → ℝ → ℝ := fun i t => c i (t-S)

attribute [local irreducible] FlowAnalysis.TorusSobolev.HasOrder

variable {G : ι → C(Torus,Plane)} {ν T a b d : ℝ} {f : ℝ → L2} {x y z : L2}
  {c e : ι → ℝ → ℝ} {m : ℕ}

/-- Reachability by physical weak solutions on an absolute time interval. -/
def Reach (G : ι → C(Torus,Plane)) (ν : ℝ) (f : ℝ → L2) (a b : ℝ) (x y : L2) : Prop :=
  ∃ c : ι → ℝ → ℝ, Signals (b-a) c ∧ ∃ u,
    Solution ν (b-a) x (total (fun t => f (a+t)) G c) u ∧ u (b-a) = y

omit [Fintype ι] in
theorem append_admissible {S D : ℝ} (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hc : Signals S c) (he : Signals D e) :
    Signals (S+D) (c + translate S e) := by
  have hs : Signals (S+D) (translate S e) := fun i =>
    ControlFoundations.FinalInterval.shift_admissible (c := fun _ => e i) hS (fun _ => he i) 0
  intro i
  have hsub : tsupport (c i) ⊆ Ioo 0 (S+D) :=
    (hc i).2.2.trans (Ioo_subset_Ioo_right (le_add_of_nonneg_right hD))
  exact ⟨(hc i).1.add (hs i).1,(hc i).2.1.add (hs i).2.1,
    (tsupport_add (c i) (translate S e i)).trans (union_subset hsub (hs i).2.2)⟩

theorem append_force (G : ι → C(Torus,Plane)) (f : ℝ → L2)
    (hc : Signals (b-a) c) (he : Signals (d-b) e) :
    join (b-a) (total (fun t => f (a+t)) G c) (total (fun t => f (b+t)) G e) =
      total (fun t => f (a+t)) G (c + translate (b-a) e) := by
  funext t
  rcases le_or_gt t (b-a) with ht | ht
  · have hz : ∀ i, translate (b-a) e i t = 0 := by
      intro i
      by_contra hn
      exact (not_lt_of_ge (sub_nonpos.mpr ht)) ((he i).2.2 (subset_tsupport (e i) hn)).1
    simp only [join_left _ _ ht,total,Pi.add_apply,hz,add_zero]
  · have hz : ∀ i, c i t = 0 := by
      intro i
      by_contra hn
      exact ht.not_ge ((hc i).2.2 (subset_tsupport (c i) hn)).2.le
    simp only [join_right _ _ ht,total,Pi.add_apply,hz,zero_add,translate,
      show b + (t - (b-a)) = a+t by ring]

theorem Reach.eq_of_same_time (h : Reach G ν f a a x y) : x = y := by
  obtain ⟨_,_,_,hu,hy⟩ := h
  rw [sub_self] at hy
  exact hu.initial.symm.trans hy

/-- The same result holds for a zero-length first or second interval. -/
theorem Reach.append (hab : a ≤ b) (hbd : b ≤ d)
    (hxy : Reach G ν f a b x y) (hyz : Reach G ν f b d y z) : Reach G ν f a d x z := by
  rcases hab.eq_or_lt with rfl | hab
  · rwa [hxy.eq_of_same_time]
  rcases hbd.eq_or_lt with rfl | hbd
  · rwa [← hyz.eq_of_same_time]
  obtain ⟨c,hc,u,hu,rfl⟩ := hxy
  obtain ⟨e,he,v,hv,rfl⟩ := hyz
  have h₁ := sub_pos.mpr hab
  have h₂ := sub_pos.mpr hbd
  have hw := join_solution h₁ h₂ hu hv
  rw [append_force G f hc he] at hw
  rw [Reach,show d-a = b-a+(d-b) by ring]
  exact ⟨_,append_admissible h₁.le h₂.le hc he,_,hw,join_terminal _ _ h₂ u v⟩

theorem Reach.of_free {u : ℝ → L2}
    (hu : Solution ν (b-a) x (fun t => f (a+t)) u) (hy : u (b-a) = y) :
    Reach G ν f a b x y := by
  refine ⟨0,fun _ => ⟨contDiff_const, HasCompactSupport.zero, by simp⟩,u,?_,hy⟩
  have h : total (fun t => f (a+t)) G 0 = (fun t => f (a+t)) := by
    funext t
    simp [total]
  rwa [h]

theorem Reach.at_zero (h : Reach G ν f 0 T x y) :
    ∃ c : ι → ℝ → ℝ, Signals T c ∧ ∃ u, Solution ν T x (total f G c) u ∧ u T = y := by
  simpa only [Reach,sub_zero,zero_add] using h

/-- The parameter family of endpoints is continuous in the normalized
Hᵐ topology. The pointwise witnesses are physical solutions on the
torus of period 2π. -/
def evolution (K : Type*) [TopologicalSpace K] (G : ι → C(Torus,Plane))
    (m : ℕ) (ν T : ℝ) (f : ℝ → L2) (he : FreeEndpoint m ν T f) :
    ControlFoundations.Families.Evolution C(K,phase m) where
  terminalTime := T
  reaches a b U V := a ≤ b ∧ ∀ p,
    Reach G ν f a b (realization m (U p).val) (realization m (V p).val)
  concatenate := by
    intro a b d U V W h h'
    exact ⟨h.1.trans h'.1,fun p => Reach.append h.1 h'.1 (h.2 p) (h'.2 p)⟩
  endpoint := by
    intro a b ha hb hab U
    obtain ⟨F,hF⟩ := he a b ha hb hab
    refine ⟨F.comp U,hab.le,?_⟩
    intro p
    obtain ⟨u,hu,hend⟩ := hF (U p)
    exact Reach.of_free hu hend

end Planar.FiniteControls
