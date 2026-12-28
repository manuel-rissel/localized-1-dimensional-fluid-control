module
public import SingleControl.DiskMixed
public import SingleControl.DiskTorus
public import ControlFoundations.SmoothCurlSeparation

/-!
# Two independent stream functions in a periodic chart

The translated local velocities extend by zero to smooth torus fields.
The annihilator argument is on order one. Pulling back a closed energy
subspace by the Sobolev inclusion gives the order-zero result as well.
-/

@[expose] public noncomputable section
namespace SingleControl.Disk
open Set MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize)
open PhysicalPhaseSpace (solenoidalFields)
open TorusSobolev (Sobolev)
open SmoothCurlSeparation (lifted closed_lifted realize_mem_lifted)
open Planar.Interior Planar.TorusCriterion
open TwoDisk (Supported)
open LocalTorusForcing (toTorus)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
local notation "P" => (ℝ × ℝ)
local notation "euc" => Complex.equivRealProdCLM.symm
local notation "𝔻" => Shifts.disk
local notation "ℒ" => FlowAnalysis.LinearizedVorticityOperator.mixed

variable {O : Set P} {p y : P} {r ρ : ℝ} {ψ χ : P → ℝ}

/-- The velocity of the translated stream function is supported in the chart. -/
theorem translated_stream (hr : 0 < r) (hrρ : r < ρ) (hz : 𝔻 p (4*ρ) ⊆ O)
    (hψ : ContDiff ℝ ∞ ψ) (hsψ : tsupport ψ ⊆ 𝔻 0 r) (hy : y ∈ 𝔻 p (3*ρ)) :
    Supported O (LocalizedBoundary.Extension.field (Shifts.move ψ y)) := by
  have hs (x : P) (hx : x ∈ tsupport ψ) : Planar.Profile.sq x ≤ r^2 := by
    have he : Planar.Profile.sq (x-0) < r^2 := hsψ hx
    rw [sub_zero] at he
    exact he.le
  have hψ' := Shifts.move_smooth hψ y
  have hcompact := Shifts.move_compact (Shifts.compact_of_radius hr hs) y
  have hfield := WallEvolution.field_support (Shifts.move ψ y)
  refine ⟨LocalizedBoundary.Extension.field_smooth hψ',
    hcompact.of_isClosed_subset (isClosed_tsupport _) hfield, hfield.trans ?_,
    LocalizedBoundary.Extension.field_div hψ'⟩
  intro x hx
  apply hz
  have hρ := hr.trans hrρ
  rw [Shifts.mem_disk (by positivity : 0 < 4*ρ)]
  exact (dist_triangle (euc x) (euc y) (euc p)).trans_lt (by
    linarith [Shifts.move_radius hr hs hx, (Shifts.mem_disk (by positivity : 0 < 3*ρ)).mp hy])

/-- Lemma 5.1 on the torus, in either topology. The mixed term and the
quadratic term are tested directly as periodic velocities. -/
theorem lemma_5_1_torus (ho : Flat O) {m : ℕ} (hm : m ≤ 1)
    {E : Submodule ℝ (Sobolev (m:ℝ))} (hc : IsClosed (E : Set (Sobolev (m:ℝ))))
    (hr : 0 < r) (hrρ : r < ρ) (hz : 𝔻 p (4*ρ) ⊆ O)
    (hψ : ContDiff ℝ ∞ ψ) (hnψ : ψ ≠ 0) (hsψ : tsupport ψ ⊆ 𝔻 0 r)
    (hχ : ContDiff ℝ ∞ χ) (hnχ : χ ≠ 0) (hsχ : tsupport χ ⊆ 𝔻 0 r)
    (hp : ∀ (y : P) (hy : y ∈ 𝔻 p (3*ρ)) (z : P) (hz' : z ∈ 𝔻 p (3*ρ)),
      realize m (ℒ (wrap (translated_stream hr hrρ hz hψ hsψ hy))
        (wrap (translated_stream hr hrρ hz hχ hsχ hz'))) ∈ E) :
    (∀ U V : SmoothField, U ∈ solenoidalFields → V ∈ solenoidalFields →
      supportedIn U (toTorus '' 𝔻 p (ρ-r)) → supportedIn V (toTorus '' 𝔻 p (ρ-r)) →
      realize m (ℒ U V) ∈ E) ∧
    (∀ U : SmoothField, U ∈ solenoidalFields → supportedIn U (toTorus '' 𝔻 p (ρ-r)) →
      realize m (B U) ∈ E) := by
  suffices h : ∀ U V : SmoothField, U ∈ solenoidalFields → V ∈ solenoidalFields →
      supportedIn U (toTorus '' 𝔻 p (ρ-r)) → supportedIn V (toTorus '' 𝔻 p (ρ-r)) →
      realize m (ℒ U V) ∈ E by
    refine ⟨h, fun U hu hs => ?_⟩
    rw [B, map_smul]
    exact E.smul_mem _ (h U U hu hu hs hs)
  intro U V hU hV hUs hVs
  have hd := sub_pos.mpr hrρ
  have hD := (TwoDisk.closure_disk_small hd (show ρ-r < 4*ρ by linarith)).trans hz
  obtain ⟨u, hu, hu'⟩ := ho.unwrap hd hD hU hUs
  obtain ⟨v, hv, hv'⟩ := ho.unwrap hd hD hV hVs
  have he := realize_mem_lifted (A := E) hm
  apply (he _).mp
  apply (Separation.mem_iff_all_annihilators_vanish (lifted E hm) (closed_lifted hc hm) _).mpr
  intro φ hφ
  obtain ⟨H, hi, hpair⟩ := mixed_density ho φ
  have hsub := subset_closure.trans hD
  rw [hu'.unique (ho.rep (hu.mono hsub)), hv'.unique (ho.rep (hv.mono hsub)), hpair]
  obtain ⟨f, hf, hfc, hfs, hf'⟩ := TwoDisk.stream hu.smooth hu.compact hu.sol hd hu.inside
  obtain ⟨g, hg, hgc, _, hg'⟩ := TwoDisk.stream hv.smooth hv.compact hv.sol hd hv.inside
  rw [← hf', ← hg', TwoDisk.mixed_fields]
  refine mixed_pairing hi hr hrρ hψ hnψ hsψ hχ hnχ hsχ ?_ hf hfc hfs hg hgc
  intro y hy z hz'
  have h := hφ _ ((he _).mpr (hp y hy z hz'))
  rw [hpair, TwoDisk.mixed_fields] at h
  exact h

end SingleControl.Disk
