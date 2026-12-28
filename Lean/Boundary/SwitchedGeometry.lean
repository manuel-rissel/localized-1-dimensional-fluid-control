module

public import Boundary.SwitchedFlow

/-!
# Construction of the switched geometry from two autonomous flows

The two populations and their inverse labels are recovered before any test
function or scalar is chosen. Equality of final positions first cancels
the two common reverse pulses. In the first pulse, the later inlet label
would then lie on an earlier surviving path, which is impossible.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Filter MeasureTheory Spatial Characteristics Switched

namespace Switched.Pair

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {X Y : Plane → Plane} {A d L m S : ℝ}
  (p : Pair X Y A)

omit spatialPair in
theorem off_domain (hΩ : IsOpen Ω) (c : Chart Ω Γ) {y : ℝ} (hy : y ∈ Ioc (1:ℝ) 2) :
    wall c y ∉ Ω := by
  have hy' : y ∈ Ioo (0:ℝ) 5 := ⟨lt_trans (by norm_num) hy.1,hy.2.trans_lt (by norm_num)⟩
  rw [wall_eq c _ hy]
  simpa [hΩ.interior_eq] using (c.wall (c.image hy')).2

omit spatialPair in
/-- The second entry cannot be strictly later than a surviving first
entry with the same end point. This also applies when x = 0. -/
theorem order {x y : ℝ} {z w : Plane} (hd : 0 < d) (hs : p.safe Ω d x z)
    (hw : w ∉ Ω) (hy : y ≤ 5/4)
    (he : (p.path d x z).finish = (p.path d y w).finish) : y ≤ x := by
  by_contra! hxy
  have he₀ : p.α.move (d*(5/4-x)) z = p.α.move (d*(5/4-y)) w :=
    (p.β.move (-(d/4))).injective ((p.α.move (-(d/4))).injective he)
  have he₁ : p.α.move (d*(y-x)) z = w := by
    apply (p.α.move (d*(5/4-y))).injective
    rw [← p.α.add,show d*(5/4-y)+d*(y-x) = d*(5/4-x) by ring]
    exact he₀
  apply hw
  rw [← he₁]
  exact hs.1 _ ⟨mul_pos hd (sub_pos.mpr hxy),mul_le_mul_of_nonneg_left
    (by linarith) hd.le⟩

omit spatialPair in
theorem landing_inj (hΩ : IsOpen Ω) (c : Chart Ω Γ) (hd : 0 < d) :
    InjOn (p.landing c d) (labels (p.sectionSet c d)) := by
  rintro ⟨y,x⟩ ⟨hy,hx,hs⟩ ⟨y',x'⟩ ⟨hy',hx',hs'⟩ he
  have h₁ := p.order hd hs (off_domain hΩ c hy') hx'.2 he
  have h₂ := p.order hd hs' (off_domain hΩ c hy) hx.2 he.symm
  have hxx : x = x' := le_antisymm h₂ h₁
  subst x'
  have he₀ : wall c y = wall c y' :=
    (p.α.move (d*(5/4-x))).injective ((p.β.move (-(d/4))).injective
      ((p.α.move (-(d/4))).injective he))
  rw [wall_eq c _ hy,wall_eq c _ hy'] at he₀
  have hsub : Ioc (1:ℝ) 2 ⊆ Ioo (0:ℝ) 5 := fun _ h =>
    ⟨lt_trans (by norm_num) h.1,h.2.trans_lt (by norm_num)⟩
  exact Prod.ext (c.inj (hsub hy) (hsub hy') he₀) rfl

def inflow (hΩ : IsOpen Ω) (hd : 0 < d) (hj : p.Jacobian c d) : Inlet d where
  K := p.sectionSet c d
  hit := p.landing c d
  hit_meas := (p.landing_cont c d).measurable
  labels_meas := p.labels_meas hΩ c d
  inj := p.landing_inj hΩ c hd
  diff := fun q hq => (hj q hq).1
  jac := fun q hq => (hj q hq).2

def previous (Ω : Set Plane) (d : ℝ) := {z ∈ Ω | p.safe Ω d 0 z}

theorem disjoint (hΩ : IsOpen Ω) (hd : 0 < d) (hj : p.Jacobian c d) :
    Disjoint (p.F d '' p.previous Ω d) (p.inflow hΩ hd hj).R := by
  apply disjoint_left.mpr
  rintro _ ⟨z,⟨_,hs⟩,rfl⟩ ⟨⟨y,x⟩,⟨hy,hx,_⟩,he⟩
  exact (not_le_of_gt hx.1) (p.order hd hs (off_domain hΩ c hy) hx.2 he.symm)

def stage (hΩ : IsOpen Ω) (hd : 0 < d) (hj : p.Jacobian c d) : Stage Ω where
  F := p.F d
  area := p.area d
  K := p.previous Ω d
  old_meas := hΩ.measurableSet.inter (p.safe_meas hΩ d continuous_const continuous_id)
  start := fun _ h => h.1
  finish := by
    rintro _ ⟨z,⟨_,hs⟩,rfl⟩
    exact hs.2.2 _ ⟨by positivity,le_rfl⟩
  R := (p.inflow hΩ hd hj).R
  new_meas := (p.inflow hΩ hd hj).R_meas
  fresh := by
    rintro _ ⟨q,⟨_,_,hs⟩,rfl⟩
    exact hs.2.2 _ ⟨by positivity,le_rfl⟩
  separate := p.disjoint hΩ hd hj
  back := (p.inflow hΩ hd hj).back
  back_meas := (p.inflow hΩ hd hj).back_meas

def fits (hΩ : IsOpen Ω) (hd : 0 < d) (hj : p.Jacobian c d)
    (u : Test c X Y A L m S) : Fits u (p.stage hΩ hd hj) d where
  prior := p.path d 0
  enter := fun y x => p.path d x (c.ξ y)
  inflow := p.inflow hΩ hd hj
  transit := fun _ => rfl
  survival := by
    change p.previous Ω d = _
    ext z
    simp only [previous,mem_ofPred_eq,p.safe_iff u]
  kept := by
    intro y hy
    change p.sectionSet c d y = _
    ext x
    simp only [sectionSet,mem_ofPred_eq,wall_eq c y hy,p.safe_iff u,Test.kept]
  arrival := by
    intro y hy x
    change (p.path d x (wall c y)).finish = _
    rw [wall_eq c y hy]
  image := rfl
  inverse := rfl

end Switched.Pair

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {flow : SteadyFlow c} {S : ℝ}

/-- Autonomous volume-preserving flows, their flux on the inlet and smooth
extensions of the pulled-back tests. The auxiliary time S is fixed. -/
structure SwitchedMotion (flow : SteadyFlow c) (S : ℝ) where
  X : Plane → Plane
  Y : Plane → Plane
  A : ℝ
  motion : Switched.Pair X Y A
  average : ∀ z ∈ Ω, flow.Z z = X z - (1/4:ℝ) • Y z
  jacobian : ∀ d, 0 < d → motion.Jacobian c d
  tests : ∀ φ : TestSpace Ω, ∃ (L m : ℝ) (u : Test c X Y A L m S), Pullback flow φ u

def SwitchedMotion.geometry (d : SwitchedMotion flow S)
    (hd : Coordinates flow S) : SwitchedData flow S where
  X := d.X
  Y := d.Y
  average := d.average
  stage := fun n => if hn : 0 < n then
      d.motion.stage hd.opened (div_pos hd.positive (Nat.cast_pos.mpr hn)) (d.jacobian _ (div_pos hd.positive (Nat.cast_pos.mpr hn)))
    else d.motion.stage hd.opened hd.positive (d.jacobian _ hd.positive)
  tests := by
    intro φ
    obtain ⟨L,m,u,hp⟩ := d.tests φ
    refine ⟨d.A,L,m,u,hp,?_⟩
    intro n hn
    rw [dite_eq_left hn]
    exact ⟨d.motion.fits hd.opened _ _ u⟩

end LocalizedBoundary
