module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FixedWall.Pulses
public import Planar.SmoothReturn.Stability
public import Planar.Linearised.WallResponse

/-!
# Euler returns for fixed data, Proposition 4.3

For each test interval, run the two-passage comparison with the original
force translated to the start of that interval. Its finitely many jumps
are then realized on that same interval. This proves stability for the
fixed-data translation space and hence for the closure of the available increments.
-/

@[expose] public noncomputable section
namespace Planar.Interior.FixedWall
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
open Multiple (Windows family drive Packet)
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {z : X Ω}
set_option maxHeartbeats 1500000

open Seed (ProgramComparison smoothCurl smoothCurl_dense)
open Passage (Motion Data Velocity return_comparison)
open WallEvolution (rule Driven state evolution response)
variable {dom : Domain Ω Γ} {Y : Motion Ω} {D : Data Ω} {s S : ℝ}

/-- Turn a short-program comparison into translations on physical
subintervals. Each comparison program uses jumps from the fixed-data
space and is realized before passing to the approximation limit. -/
theorem of_comparison (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hc : ProgramComparison (translations ν T F w) z) :
    z ∈ translations ν T F w := by
  intro l d hl hd ht K _ _ y
  apply of_jump
  intro U hU A ε hε
  have hg := shift hl hd.le ht hf
  obtain ⟨C,hC,he⟩ := hc ν d hν hd _ hg K A
  let δ := ε / (2*C+3)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδε : (2*C+3)*δ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨s,a,hs⟩ := ControlFoundations.Families.finite_combination_approximation _
    (smoothCurl_dense dom) U δ hδ
  let L := ∑ v : s, a v • ContinuousMap.const K ((v : smoothCurl Ω) : X Ω)
  have hL : dist L U < δ := hs
  obtain ⟨_,_,hj⟩ := Multiple.earlier dom hν hd hg hU
  obtain ⟨b,hp,⟨V,hV,_,hv⟩,hb⟩ := ((he L ⟨s,a,rfl⟩ δ hδ).and
    ((hj δ hδ).and ((eventually_gt_nhds hd).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨W,p,hw⟩ := hp V
  have hw' := realize dom hν hf hl ht hb (subset_closure hV) le_rfl p
  obtain ⟨W',hw'',he'⟩ := Metric.mem_closure_iff.mp hw' δ hδ
  refine ⟨W',hw'',?_⟩
  let Z := A • ContinuousMap.const K z
  have hvl : dist V L < δ+δ := by
    rw [dist_comm] at hL
    exact (dist_triangle _ U _).trans_lt (add_lt_add hv hL)
  calc
    dist (U + Z) W' ≤ dist (U + Z) (L + Z) + dist (L + Z) W' := dist_triangle _ _ _
    _ ≤ dist U L + (dist (L + Z) W + dist W W') := by
      rw [dist_add_right]
      exact add_le_add le_rfl (dist_triangle _ _ _)
    _ < δ + ((C * (δ+δ) + δ) + δ) := by
      rw [dist_comm] at hL
      exact add_lt_add hL (add_lt_add (hw.trans_lt (by gcongr)) he')
    _ = ε := by linarith

/-- The full closed space of available directions has the return property. -/
theorem translations_stable (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (w : ι → X Ω) : Returns.Stable (rule dom) (translations ν T F w) := by
  rintro _ _ _ _ ⟨_,hS,Y,D,h,s,hs,rfl,rfl,rfl,rfl⟩ h₀ h₁ hd v hv
  exact of_comparison dom hν hf (return_comparison hS hs h.source hd h₀ h₁ h.euler hv
    ((response h.rich hs v).pair h.rich hs))

/-- Preservation of the smooth core needs only the endpoints and the
constant Euler source to belong to the closure. -/
theorem maps_core (hν : 0 < ν) (hf : MemLp F 2 τ)
    {x y f : X Ω} {U : X Ω →L[ℝ] X Ω} (h : rule dom x y f U)
    (hx : x ∈ space dom ν T F w) (hy : y ∈ space dom ν T F w)
    (hd : f ∈ space dom ν T F w) {v : X Ω} (hv : v ∈ core dom ν T F w) :
    U v ∈ core dom ν T F w := by
  have hi := space_le dom ν T F w
  have hav := translations_stable dom hν hf w _ _ _ _ h (hi hx) (hi hy) (hi hd) v hv.1
  obtain ⟨_,ht,hm⟩ := (mem_core dom hν hf).mp hv
  exact (mem_core dom hν hf).mpr ⟨available_of_translations dom hν hf hav,
    SmoothReturn.maps_tests h ht,(AngularExample.mass_conserved h _).trans hm⟩

/-- The Euler return property of the closed space A. -/
theorem stable (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ) (w : ι → X Ω) :
    Returns.Stable (rule dom) (space dom ν T F w) := by
  intro x y f U h hx hy hd v hv
  exact closure_minimal (s := (core dom ν T F w : Set (X Ω)))
    (t := U ⁻¹' (space dom ν T F w : Set (X Ω)))
    (fun _ ha => (core dom ν T F w).le_topologicalClosure (maps_core hν hf h hx hy hd ha))
    ((space_closed dom ν T F w).preimage U.continuous) hv

/-- Proposition 4.3 for the closed space of increments with the single prescribed viscosity,
horizon and body force, including either endpoint as insertion time. -/
theorem reversal_return_rule (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hd : Driven dom Y D S) (hs : s ∈ Icc 0 S)
    (hx : state dom (Y.q 0) ∈ space dom ν T F w)
    (hy : state dom (Y.q S) ∈ space dom ν T F w)
    (hD : state dom D ∈ space dom ν T F w) :
    MapsTo (evolution hd.rich hs) (space dom ν T F w) (space dom ν T F w) := by
  rcases (hs.1.trans hs.2).eq_or_lt with hS|hS
  · have he : s = S := le_antisymm hs.2 (hS.symm.le.trans hs.1)
    subst s
    intro v hv
    rw [WallEvolution.terminal hd.rich hS.le]
    exact hv
  · exact fun v hv => stable dom hν hf w _ _ _ _ ⟨S,hS,Y,D,hd,s,hs,rfl,rfl,rfl,rfl⟩
      hx hy hD v hv

/-- One physical two-time evolution from Section A.1.3 realizes all
insertion times in Proposition 4.3. -/
theorem physical_return (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hd : Driven dom Y D S) (hS : 0 ≤ S)
    (hx : state dom (Y.q 0) ∈ space dom ν T F w)
    (hy : state dom (Y.q S) ∈ space dom ν T F w)
    (hD : state dom D ∈ space dom ν T F w) :
    ∃ (V : ℝ → Plane → Plane) (A : Linearised.Wall.Operators dom V S),
      ContDiff ℝ ∞ (Function.uncurry V) ∧
      (∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t)) ∧
      ∀ s : Linearised.Time S, MapsTo
        (Linearised.Wall.velocity dom A.flow A.N (⟨S,right_mem_Icc.mpr hS⟩ : Linearised.Time S) s)
        (space dom ν T F w) (space dom ν T F w) := by
  obtain ⟨V,A,hv,hy',ha⟩ := Linearised.Wall.driven_evolution dom hd hS
  refine ⟨V,A,hv,hy',fun s => ?_⟩
  rw [← ha s]
  exact reversal_return_rule hν hf hd s.property hx hy hD

/-- The inclusion S(H) ⊆ A for any profiles with compact smooth curls
and zero circulation. -/
theorem generated_le (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hw : ∀ i, curl Ω (w i) ∈ TestSpace Ω) (hm : ∀ i, circulation (w i) = 0) :
    WallEvolution.generated dom (range w) ≤ space dom ν T F w :=
  Returns.minimal (space_closed dom ν T F w)
    (fun _ h => span_le dom hν hf hw hm (Submodule.subset_span h)) (stable dom hν hf w)

/-- The inclusion directly from physical smooth compact actuators. -/
theorem generated_profiles_le (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hw : Profiles w) : WallEvolution.generated dom (range w) ≤ space dom ν T F w :=
  generated_le dom hν hf (fun i => (hw.tests dom i).1) (fun i => (hw.tests dom i).2)

end Planar.Interior.FixedWall
