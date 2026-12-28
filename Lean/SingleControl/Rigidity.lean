module

public import SingleControl.Band
import Mathlib.Topology.Connected.LocallyConnected

/-!
# The equal-sign case of rigidity

Once local Cauchy continuation has given the identities on the component
of overlap, positive probes prevent the component ending inside the fluid.
The bounded stream cannot acquire a nonzero additive constant there.
-/

@[expose] public noncomputable section
namespace SingleControl.Rigidity
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Inlet
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} (p : Densities c)

/-- A strictly positive inlet trace cannot be odd under any transformation
of the physical wall. This also covers straight-line reflections. -/
theorem no_odd_inlet (f : Plane → ℝ) (hf : ∀ y ∈ Ioo (0:ℝ) c.L, f (c.ξ y) = p.u y)
    (ho : ∀ x ∉ c.ξ '' Ioo (0:ℝ) c.L, f x = 0)
    (S : Plane → Plane) : ¬ ∀ x ∈ c.ξ '' Ioo (0:ℝ) c.L, f (S x) = -f x := by
  intro he
  obtain ⟨y,hy⟩ := nonempty_Ioo.mpr c.pos
  have hp : 0 < f (c.ξ y) := (hf y hy).symm ▸ p.in_pos y hy
  have hn := he _ (mem_image_of_mem c.ξ hy)
  have hnonneg (x : Plane) : 0 ≤ f x := by
    by_cases hx : x ∈ c.ξ '' Ioo (0:ℝ) c.L
    · obtain ⟨z,hz,rfl⟩ := hx
      rw [hf z hz]
      exact (p.in_pos z hz).le
    · exact (ho x hx).symm.le
  exact (hnonneg (S (c.ξ y))).not_gt (hn.trans_lt (neg_neg_of_pos hp))

/-- The signed speed for the normal probe X gives equality of absolute
slopes on any tied pair. A nonnegative trace fixes their orientation. -/
theorem tied_slopes {φ : ℝ → ℝ} (hφ : ∀ y, 0 ≤ φ y) {x y t : ℝ}
    (ht : 0 < t) (hw : weight p φ x = weight p φ y) (hne : weight p φ x ≠ 0)
    (hX : -t * |deriv p.u x| = -t * |deriv p.u y|) :
    deriv p.u x = deriv p.u y ∧ φ x = φ y := by
  have h := same_sign p hφ hw hne
  have ha := mul_left_cancel₀ (neg_ne_zero.mpr ht.ne') hX
  have he : deriv p.u x = deriv p.u y := by
    rcases mul_pos_iff.mp h with ⟨hx,hy⟩|⟨hx,hy⟩
    · rwa [abs_of_pos hx,abs_of_pos hy] at ha
    · rwa [abs_of_neg hx,abs_of_neg hy,neg_inj] at ha
  have hn : deriv p.u y ≠ 0 := right_ne_zero_of_mul h.ne'
  unfold weight at hw
  rw [he] at hw
  exact ⟨he,mul_right_cancel₀ hn (mul_right_cancel₀ (abs_ne_zero.mpr hn) hw)⟩

section
variable {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X]
  {D : Set X} {S : X → X} {x : X}

/-- The topological continuation step uses only one positive function per
possible point of exit. Each identity is initially known on one component. -/
theorem no_exit (hd : IsOpen D) (hc : IsPreconnected D) (hs : Continuous S)
    (hx : x ∈ D ∩ S ⁻¹' D)
    (hprobe : ∀ y ∈ frontier D, ∃ g : X → ℝ, Continuous g ∧ (∀ z ∈ D, 0 < g z) ∧
      g y = 0 ∧ EqOn (g ∘ S) g (connectedComponentIn (D ∩ S ⁻¹' D) x)) :
    D ⊆ connectedComponentIn (D ∩ S ⁻¹' D) x := by
  let A := D ∩ S ⁻¹' D
  let U := connectedComponentIn A x
  have hxU : x ∈ U := mem_connectedComponentIn hx
  have hu : IsOpen U := (hd.inter (hd.preimage hs)).connectedComponentIn
  have hsub : U ⊆ A := connectedComponentIn_subset A x
  have hmap : MapsTo S U D := fun _ h => (hsub h).2
  have hcl : D ∩ closure U ⊆ A := by
    intro z hz
    refine ⟨hz.1,?_⟩
    change S z ∈ D
    by_contra hn
    have hb : S z ∈ frontier D :=
      ⟨hmap.closure hs hz.2,fun hi => hn (interior_subset hi)⟩
    obtain ⟨g,hg,hpos,hzero,he⟩ := hprobe _ hb
    have he' : g (S z) = g z := he.closure (hg.comp hs) hg hz.2
    exact (hpos z hz.1).ne (hzero.symm.trans he')
  have hdu : D ∩ closure U ⊆ U := by
    have hpre : IsPreconnected U := isPreconnected_connectedComponentIn
    have hi : U ⊆ D ∩ closure U := fun _ hy => ⟨(hsub hy).1,subset_closure hy⟩
    exact (hpre.subset_closure hi inter_subset_right).subset_connectedComponentIn (hi hxU) hcl
  apply hc.subset_left_of_subset_union hu isClosed_closure.isOpen_compl
    (disjoint_left.mpr fun _ hu h => h (subset_closure hu)) _ ⟨x,hx.1,hxU⟩
  intro z hz
  exact or_iff_not_imp_right.mpr fun h => hdu ⟨hz,by_contra h⟩

/-- Applying the continuation identity at a maximum and at a minimum
of the extended stream gives both inequalities for the additive constant. -/
theorem stream_increment (hd : IsOpen D) (hc : IsPreconnected D) (hk : IsCompact (closure D))
    (hs : Continuous S) (hx : x ∈ D ∩ S ⁻¹' D)
    (hprobe : ∀ y ∈ frontier D, ∃ g : X → ℝ, Continuous g ∧ (∀ z ∈ D, 0 < g z) ∧
      g y = 0 ∧ EqOn (g ∘ S) g (connectedComponentIn (D ∩ S ⁻¹' D) x))
    {ψ : X → ℝ} (hp : Continuous ψ) {r : ℝ}
    (he : EqOn (ψ ∘ S) (fun z => ψ z + r) (connectedComponentIn (D ∩ S ⁻¹' D) x)) :
    r = 0 := by
  have hU := no_exit hd hc hs hx hprobe
  have hm : MapsTo S D D := fun z hz =>
    (connectedComponentIn_subset _ x (hU hz)).2
  have hl := (he.mono hU).closure (hp.comp hs) (hp.add continuous_const)
  have hn : (closure D).Nonempty := ⟨x,subset_closure hx.1⟩
  obtain ⟨u,hu,hu'⟩ := hk.exists_isMaxOn hn hp.continuousOn
  obtain ⟨v,hv,hv'⟩ := hk.exists_isMinOn hn hp.continuousOn
  have h₁ : ψ (S u) ≤ ψ u := hu' (hm.closure hs hu)
  have h₂ : ψ v ≤ ψ (S v) := hv' (hm.closure hs hv)
  rw [show ψ (S u) = ψ u + r from hl hu] at h₁
  rw [show ψ (S v) = ψ v + r from hl hv] at h₂
  linarith

end
/-- For the standard inlet the continued equal-sign identities cannot
hold for distinct parameters. The hypotheses state exactly which local
identities and positive harmonic probes are still needed. -/
theorem no_tied_arcs (d : Domain Ω Γ) {S : Plane → Plane} (hs : Continuous S)
    {x : Plane} (hx : x ∈ Ω ∩ S ⁻¹' Ω)
    (hprobe : ∀ y ∈ frontier Ω, ∃ g : Plane → ℝ, Continuous g ∧ (∀ z ∈ Ω, 0 < g z) ∧
      g y = 0 ∧ EqOn (g ∘ S) g (connectedComponentIn (Ω ∩ S ⁻¹' Ω) x))
    {ψ : Plane → ℝ} (hp : Continuous ψ) {r : ℝ}
    (he : EqOn (ψ ∘ S) (fun z => ψ z + r) (connectedComponentIn (Ω ∩ S ⁻¹' Ω) x))
    (hder : ∀ y ∈ Ioo (0:ℝ) c.L, deriv (ψ ∘ c.ξ) y = -p.u y)
    {a b : ℝ} (ha : a ∈ Ioo 0 c.L) (hb : b ∈ Ioo 0 c.L)
    (hm : S (c.ξ a) = c.ξ b) : a = b := by
  let := d.simplyConnected
  have hc : IsPreconnected Ω := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have hr := stream_increment d.isOpen hc d.bounded.isCompact_closure hs hx hprobe hp he
  have hA : c.ξ a ∈ closure Ω := by
    have hw := c.wall (show a ∈ Icc 0 c.L ∪ Icc c.d c.e from Or.inl (Ioo_subset_Icc_self ha))
    obtain ⟨U,_,hU⟩ := d.arc
    exact (show c.ξ a ∈ U ∩ frontier Ω from Set.mem_of_mem_of_subset hw hU.subset).2.1
  have hU := no_exit d.isOpen hc hs hx hprobe
  have hval : ψ (S (c.ξ a)) = ψ (c.ξ a) + r :=
    (he.mono hU).closure (hp.comp hs) (hp.add continuous_const) hA
  rw [hm, hr, add_zero] at hval
  have hslt : StrictAntiOn (ψ ∘ c.ξ) (Ioo 0 c.L) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) (hp.comp c.smooth.continuous).continuousOn
    intro y hy
    rw [hder y (interior_subset hy)]
    exact neg_neg_of_pos (p.in_pos y (interior_subset hy))
  exact hslt.injOn ha hb hval.symm

end SingleControl.Rigidity
