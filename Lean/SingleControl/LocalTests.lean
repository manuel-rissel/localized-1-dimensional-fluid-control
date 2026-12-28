module
public import SingleControl.Branch
public import SingleControl.Green
public import SingleControl.Collar

/-!
# The equal-orientation rigidity reduction in physical coordinates

The local inputs are recorded explicitly. In particular, construction
of the bump probes and verification of their boundary jets remain
separate PDE tasks. Neither global continuation nor separation is an
input of the reduction.
-/
@[expose] public noncomputable section
namespace SingleControl.Rigidity
open Set LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open FlowAnalysis.PlanarHarmonic SingleControl.Inlet SingleControl.Inlet.Band
open scoped ContDiff

variable {Ω Γ D U : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {a b d t : ℝ} {P : Type} {V : P → ℝ → ℝ × ℝ} {Y : ℝ → ℝ}

/-- A crossing neighbourhood and an exterior open set.
The domain of harmonicity is the overlap component. -/
structure Patch (Ω U D : Set Plane) : Prop where
  op : IsOpen D
  conn : IsPreconnected D
  cross : (U ∩ D).Nonempty
  outside : ∃ E, IsOpen E ∧ E.Nonempty ∧ E ⊆ D \ Ω
  inside : Ω ∩ D ⊆ U

structure WallData (Ω U D : Set Plane) (f : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  harmonic : ∀ x ∈ U, coordinateLaplacian f x = 0
  value : ∀ x ∈ frontier Ω ∩ D, f x = 0
  derivative : ∀ x ∈ frontier Ω ∩ D, fderiv ℝ f x = 0

theorem WallData.equal (dom : Domain Ω Γ) (hu : IsOpen U) (hc : IsPreconnected U)
    (hi : U ⊆ Ω) (hD : Patch Ω U D) {f g : Plane → ℝ} (h : WallData Ω U D (f-g)) :
    EqOn f g U := by
  obtain ⟨E,he,hne,hs⟩ := hD.outside
  have hz := cauchy_zero dom hu hc hi hD.op hD.conn hD.cross he hne hs h.smooth
    (fun x hx => h.harmonic x (hx.elim id (fun h => hD.inside h)))
    (fun x hx => ⟨h.value x hx,h.derivative x hx⟩)
  exact fun x hx => sub_eq_zero.mp (hz hx)

def overlap (Ω : Set Plane) (R : Rigid) (x : Plane) :=
  connectedComponentIn (Ω ∩ R.act ⁻¹' Ω) x

/-- Two tests whose boundary traces have disjoint supports, and a stream
with the specified tangential derivative. Data for all three differences
are imposed on one patch. -/
def LocalTests (p : Densities c) (R : Rigid) : Prop :=
  ∃ x ∈ Ω ∩ R.act ⁻¹' Ω, ∃ D, Patch Ω (overlap Ω R x) D ∧
    ∃ g h ψ : Plane → ℝ, Continuous g ∧ Continuous h ∧ Continuous ψ ∧
    (∀ z ∈ Ω, 0 < g z) ∧ (∀ z ∈ Ω, 0 < h z) ∧ (∀ z ∈ frontier Ω, g z * h z = 0) ∧
    (∀ s ∈ Ioo (0:ℝ) c.L, deriv (ψ ∘ c.ξ) s = -p.u s) ∧
    WallData Ω (overlap Ω R x) D (g ∘ R.act - g) ∧
    WallData Ω (overlap Ω R x) D (h ∘ R.act - h) ∧
    ∃ r : ℝ, WallData Ω (overlap Ω R x) D (ψ ∘ R.act - fun z => ψ z + r)

theorem LocalTests.fixed (dom : Domain Ω Γ) {R : Rigid} (h : LocalTests p R)
    (ha : a ∈ Ioo 0 c.L) (hb : b ∈ Ioo 0 c.L) (hm : R.act (c.ξ a) = c.ξ b) :
    a = b := by
  obtain ⟨x,hx,D,hD,g,h,ψ,hg,hh,hψ,hpg,hph,hd,hdψ,hg',hh',r,hψ'⟩ := h
  have hu : IsOpen (overlap Ω R x) :=
    (dom.isOpen.inter (dom.isOpen.preimage R.smooth.continuous)).connectedComponentIn
  have hc : IsPreconnected (overlap Ω R x) := isPreconnected_connectedComponentIn
  have hi : overlap Ω R x ⊆ Ω := (connectedComponentIn_subset _ x).trans inter_subset_left
  refine no_tied_arcs p dom R.smooth.continuous hx ?_ hψ
    (hψ'.equal dom hu hc hi hD) hdψ ha hb hm
  intro y hy
  rcases mul_eq_zero.mp (hd y hy) with hg₀|hh₀
  · exact ⟨g,hg,hpg,hg₀,hg'.equal dom hu hc hi hD⟩
  · exact ⟨h,hh,hph,hh₀,hh'.equal dom hu hc hi hD⟩

/-- Given the bracket responses at the two arcs and local harmonic
boundary data, a single finite list distinguishes every pair.
This is a conditional reduction for the standard positive trace. -/
theorem separation_of_local_tests (dom : Domain Ω Γ) (B : Band p t)
    (hY : ContinuousOn Y (Ioo 0 c.L)) (hV : ∀ k, ContinuousOn (V k) (Ioo 0 c.L))
    (hjets : ∀ a b d, Parallel p Y V a b d → ∀ s ∈ Ioo a b,
      Collar.Responses (curvature (inlet c) s) (curvature (inlet c) (s+d)) s)
    (hwall : ∀ a b d, Parallel p Y V a b d → ∀ R : Rigid,
      (∀ s ∈ Ioo a b, R.act (c.ξ s) = c.ξ (s+d) ∧
        R.linear ((inlet c).normal s) = (inlet c).normal (s+d)) → LocalTests p R) :
    ∃ l r : ℝ, l < r ∧ Ioo l r ⊆ Ioo B.low B.high ∧ ∃ L : Finset P, ∀ i j,
      (EqOn (B.W i) (B.W j) (Ioo l r) ∨ ∀ s ∈ Ioo l r, B.W i s ≠ B.W j s) ∧
      ∀ s ∈ Ioo l r, B.Tied i j Y V L s → i = j := by
  apply B.separates_of_no_parallel hY hV
  intro a b d hp
  obtain ⟨R,hR⟩ := arc_rigidity c hp.interval hp.inside hp.shifted
    (fun u hu => (hjets a b d hp u hu).eq.symm)
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr hp.interval
  have h := (hwall _ _ _ hp R hR).fixed dom (hp.inside hs) (hp.shifted s hs) (hR s hs).1
  exact hp.nonzero (by linarith)

end SingleControl.Rigidity
