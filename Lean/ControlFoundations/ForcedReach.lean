module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.FinalInterval
public import ControlFoundations.ForcedPhase
public import ControlFoundations.Families

/-!
# Concatenating controls with a prescribed background force

The control and solution on each interval use local time measured from
its left endpoint. At a join the prescribed force is the same function
of absolute time. The compactly supported coefficients extend smoothly
by zero, so adding the translated second control preserves admissibility.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForcedReach

open Set Registry FinalInterval WeakGluing Families ForcedEvolution
open PhysicalObservations (realization)

attribute [local irreducible] FlowAnalysis.TorusSobolev.HasOrder

variable {G : Fin 2 → C(Torus,Plane)} {ν T a b d : ℝ} {f : ℝ → L2} {x y z : L2}
  {c e : Coeff} {m : ℕ}

/-- Reachability by physical weak solutions on an absolute time interval. -/
def Reach (G : Fin 2 → C(Torus,Plane)) (ν : ℝ) (f : ℝ → L2) (a b : ℝ) (x y : L2) : Prop :=
  ∃ c : Coeff, Admissible (b-a) c ∧ ∃ u,
    Solution ν (b-a) x (totalForce (fun t => f (a+t)) G c) u ∧ u (b-a) = y

theorem append_admissible {S D : ℝ} (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hc : Admissible S c) (he : Admissible D e) :
    Admissible (S+D) (c + shift S e) := by
  have hs := shift_admissible hS he
  intro i
  have hsub : tsupport (c i) ⊆ Ioo 0 (S+D) :=
    (hc i).2.2.trans (Ioo_subset_Ioo_right (le_add_of_nonneg_right hD))
  exact ⟨(hc i).1.add (hs i).1,(hc i).2.1.add (hs i).2.1,
    (tsupport_add (c i) (shift S e i)).trans (union_subset hsub (hs i).2.2)⟩

theorem append_force (G : Fin 2 → C(Torus,Plane)) (f : ℝ → L2)
    (hc : Admissible (b-a) c) (he : Admissible (d-b) e) :
    join (b-a) (totalForce (fun t => f (a+t)) G c) (totalForce (fun t => f (b+t)) G e) =
      totalForce (fun t => f (a+t)) G (c + shift (b-a) e) := by
  funext t
  rcases le_or_gt t (b-a) with ht | ht
  · have hz : ∀ i, shift (b-a) e i t = 0 := by
      intro i
      by_contra hn
      exact (not_lt_of_ge (sub_nonpos.mpr ht)) ((he i).2.2 (subset_tsupport (e i) hn)).1
    simp only [join_left _ _ ht,totalForce,forcing,Pi.add_apply,hz,add_zero]
  · have hz : ∀ i, c i t = 0 := by
      intro i
      by_contra hn
      exact ht.not_ge ((hc i).2.2 (subset_tsupport (c i) hn)).2.le
    simp only [join_right _ _ ht,totalForce,forcing,Pi.add_apply,hz,zero_add,shift,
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
  refine ⟨0,zero_admissible _,u,?_,hy⟩
  have h : totalForce (fun t => f (a+t)) G 0 = (fun t => f (a+t)) := by
    funext t
    simp [totalForce,forcing]
  rwa [h]

theorem Reach.at_zero (h : Reach G ν f 0 T x y) :
    ∃ c : Coeff, Admissible T c ∧ ∃ u, Solution ν T x (totalForce f G c) u ∧ u T = y := by
  simpa only [Reach,sub_zero,zero_add] using h

/-- A continuously chosen endpoint for the prescribed force with zero controls. -/
def FreeEndpoint (m : ℕ) (ν T : ℝ) (f : ℝ → L2) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → b ≤ T → a < b → ∃ F : C(phase m,phase m),
    ∀ x, ∃ u, Solution ν (b-a) (realization m x.val) (fun t => f (a+t)) u ∧
      u (b-a) = realization m (F x).val

/-- The parameter family of endpoints is continuous in the normalized
Hᵐ topology. The pointwise witnesses are physical solutions on the
torus of period 2π. -/
def evolution (K : Type*) [TopologicalSpace K] (G : Fin 2 → C(Torus,Plane))
    (m : ℕ) (ν T : ℝ) (f : ℝ → L2) (he : FreeEndpoint m ν T f) :
    Evolution C(K,phase m) where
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

end ControlFoundations.ForcedReach
