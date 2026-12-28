module
public import SingleControl.UniformReturnFollow

/-! Uniform availability under the full return rule on bounded domains. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K ν T h C : ℝ}
open Planar.Interior Passage WallEvolution
namespace Bounded
variable {a b c l L R M : ℝ} {ι : Type} [Fintype ι] {w : ι → X Ω} {u v : ℝ → ι → ℝ → ℝ}
  {dom : Domain Ω Γ}
variable {J : Type} [MetricSpace J] [CompactSpace J]
  {N A : C(J,ℝ)} {Y : Motion Ω} {Z Z' : Curve Ω J} {S s t ε δ : ℝ}
  {x y : X Ω}
variable {D : Data Ω} {B : Set (Solenoidal Ω)} {hl : 0 < l}
  {k : VelocityInterpolation Ω K}
variable {p : Curve Ω J} {j : Labels Ω l L R T J} {H₀ : ℝ}
  {U : ℝ × J → Data Ω} {P : ℝ → Data Ω}
variable {f g u₀ : Family Ω l L R T} {r : ℝ}
variable {V W : Solenoidal Ω} {η : ℝ}

theorem room (S H₀ : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ (gain S H₀ * (3*gain S H₀+2)+2) * η < ε := by
  have hg := gain_pos S H₀
  let D := gain S H₀ * (3*gain S H₀+2)+2
  have hd : 0 < D := by unfold D; positivity
  exact ⟨ε/2/D,by positivity,(mul_div_cancel₀ (ε/2) hd.ne').trans_lt (half_lt_self hε)⟩

/-- The force may vary throughout the Euler path. Both admissibility
rules follow from the same uniform construction. -/
theorem stable (dom : Domain Ω Γ) (w : ι → X Ω) (hl : 0 < l) (L R T : ℝ)
    (kind : Energy.Forcing) :
    Energy.Stable dom (energy Ω) kind (translations dom w hl L R T) := by
  intro S hS Y hy _ hstart hend hF s hs V W hgraph hv
  have hY := hy.along (E := initialSpace dom w hl L R T) hS hF
  obtain ⟨K,⟨k⟩⟩ := dom.velocity_interpolation
  obtain ⟨H₀,h₀,hgrad⟩ := hy.gradient_bound
  have hg : ∀ t ∈ Icc 0 S, Dominated dom k H₀ (Y.q t) :=
    fun t ht => leading dom k (hy.admissible t ht) (hgrad t ht)
  apply mem_space.mpr
  intro B hB M ε hM hε
  obtain ⟨η,hη,hη'⟩ := room S H₀ hε
  obtain ⟨c,hc,hsmall⟩ := small_charge dom S R hη
  obtain ⟨J,mJ,cJ,N,Z,Z',j,hn,hj,hz,hz',he⟩ :=
    align hy hs hgraph hB hM hl hη hc L R T
  have hp := pair dom k hl h₀ hs hB hM hj hn hY hstart hend hg hz hz'
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (hp.and hsmall)
  obtain ⟨ρ,hρ,hshort⟩ := short (L := L) (R := R) (T := T) dom hl B hB η hη
  refine ⟨min ρ (4*S*δ),by positivity,fun a b hab htime => ?_⟩
  rw [lt_min_iff] at htime
  let d := (a+b)/2
  have hd₁ : a < d := by unfold d; linarith [hab.2.1]
  have hd₂ : d < b := by unfold d; linarith [hab.2.1]
  have ha : Window T a d := ⟨hab.1,hd₁,hd₂.le.trans hab.2.2⟩
  have h₁ := hshort a d ha ((sub_lt_sub_right hd₂ a).trans htime.1)
  let h := (b-d)/(2*S)
  have hh : 0 < h := div_pos (sub_pos.mpr hd₂) (by positivity)
  have ht : b-d = 2*S*h := (mul_div_cancel₀ _ (by positivity : 2*S ≠ 0)).symm
  have hδ' : dist h 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hh]
    apply (div_lt_iff₀ (by positivity : 0 < 2*S)).mpr
    unfold d
    linarith [htime.2]
  obtain ⟨hp',hc'⟩ := hd hδ'
  obtain ⟨r,hr,p,q⟩ := hp' hh d b (hab.1.trans hd₁.le) hab.2.2 ht
  exact follow_pair hB hM he hv h₀ hh hη hc' hη' ha hab.2.2 ht.le hr h₁ p q

theorem stable_one (dom : Domain Ω Γ) (w : ι → X Ω) (hl : 0 < l) (L R T : ℝ)
    (kind : Energy.Forcing) :
    Energy.Stable dom (Energy.identity Ω) kind (initialSpace dom w hl L R T) := by
  intro S hS Y hy ht hstart hend hF s hs x y hgraph hx
  rw [Energy.graph_one] at hgraph
  subst y
  exact stable dom w hl L R T kind S hS Y hy ht hstart hend hF s hs _ _
    (subset_closure ⟨x,rfl⟩) hx

theorem translated_zero (dom : Domain Ω Γ) (hw : FixedWall.Profiles w)
    (hl : 0 < l) (L R T : ℝ) (kind : Energy.Forcing) :
    Energy.space dom (energy Ω) kind (range w) ≤ translations dom w hl L R T := by
  refine Energy.minimal ⟨?_,closed_space _,stable dom w hl L R T kind⟩
  rintro _ ⟨i,rfl⟩
  exact profile_mem dom hl hw i

theorem translated_one (dom : Domain Ω Γ) (hw : FixedWall.Profiles w)
    (hl : 0 < l) (L R T : ℝ) (kind : Energy.Forcing) :
    Energy.space dom (Energy.identity Ω) kind (range w) ≤ initialSpace dom w hl L R T := by
  refine Energy.minimal ⟨?_,(closed_space (clock dom w hl L R T)).preimage (energy Ω).continuous,
    stable_one dom w hl L R T kind⟩
  rintro _ ⟨i,rfl⟩
  exact profile_mem dom hl hw i

end Bounded
end SingleControl.UniformReturn
