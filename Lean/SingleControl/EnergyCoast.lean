module
public import SingleControl.EnergyPropagator
public import SingleControl.EnergySchedule

/-!
# From kinetic-energy translations to strong endpoint translations

A final short interval of free evolution converts an energy approximation
of a translated strong state into a strong approximation. The strong states
at the launch time range over a common compact set.
-/
@[expose] public noncomputable section
namespace SingleControl.Energy
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution AngularExample Shifts
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 1200000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {kind : Forcing}
  {W : Set (X Ω)} {o : Plane} {v : X Ω}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j : X Ω →L[ℝ] V} {E : Submodule ℝ V}

open Multiple DiskControl
open Seed (Advance)
variable {K : Type} [MetricSpace K] [CompactSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y U : C(K,X Ω)} {ν T : ℝ} {F : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem coast_translation (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 τ)
    {L : Submodule ℝ (X Ω)} (hp : ∀ b ∈ Ioo (0:ℝ) T, L ≤ directions (family K ν b y F w))
    (hx : energy Ω v ∈ DiskControl.space L) (hu : U ∈ family K ν T y F w) (A : C(K,ℝ)) :
    U + A • ContinuousMap.const K v ∈ closure (family K ν T y F w) := by
  have hd := half_pos hT
  have ht := half_lt_self hT
  obtain ⟨S,hS⟩ := dom.terminal_values hν (dom.strong_evolution hν) ht hf
  have hs := Free.stability_of_curl dom hν ht hf
    (Free.half_curl dom hν (dom.strong_evolution hν) ht hf hS)
    (Free.short_curl dom hν (dom.strong_evolution hν) hd ht hf hS)
  obtain ⟨J,hJ,he⟩ := earlier dom hν hT hf hu
  let B := A • ContinuousMap.const K v
  let C := (fun p : X Ω × X Ω => p.1 + p.2) '' (J ×ˢ range B)
  have hc : IsCompact C :=
    (hJ.prod (isCompact_range B.continuous)).image (continuous_fst.add continuous_snd)
  rw [← closure_closure]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hhalf := half_pos hε
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhdsWithin_iff.mp (he (ε/2) hhalf)
  obtain ⟨d,hd',hclose⟩ := Boundary.short_uniform (energy Ω) S (min r (T/2)) (lt_min hr hd)
    (hs.short dom.curl_bijective hd ht hf) C hc (ε/2) hhalf
  have hdt : d ∈ Ioo 0 (T/2) := ⟨hd'.1,(lt_min_iff.mp hd'.2).2⟩
  have hb : 0 < T-d := sub_pos.mpr (hdt.2.trans ht)
  have hbt : T-d < T := sub_lt_self T hdt.1
  have hbb : T-d ∈ Metric.ball T r ∩ Iio T := by
    rw [mem_inter_iff,Metric.mem_ball,Real.dist_eq,sub_right_comm,sub_self,zero_sub,
      abs_neg,abs_of_pos hdt.1]
    exact ⟨(lt_min_iff.mp hd'.2).1,hbt⟩
  obtain ⟨R,hR,hR',hRU⟩ := hr' hbb
  have hreach : project K Ω (R+B) ∈ reached (family K ν (T-d) y F w) := by
    have he' : project K Ω (R+B) =
        project K Ω R + A • ContinuousMap.const K (energy Ω v) := by
      ext1 k
      change energy Ω (R k + A k • v) = energy Ω (R k) + A k • energy Ω v
      rw [map_add,map_smul]
    rw [he']
    exact translate_one (hp _ ⟨hb,hbt⟩) (actual hR) hx A
  obtain ⟨W,hw,hg⟩ := coast dom hν hb hbt hf hreach
  refine ⟨W,hw,?_⟩
  rw [dist_comm]
  have he' : dist W (R+B) < ε/2 := by
    apply (ContinuousMap.dist_lt_iff hhalf).mpr
    intro k
    have h := hg k
    unfold Advance at h
    rw [sub_sub_cancel] at h
    obtain ⟨a,ha⟩ := h
    have he'' := val_injective dom.isOpen ((hS d hdt (energy Ω ((R+B) k)) a).trans ha.symm)
    rw [dist_eq_norm,← he'']
    exact hclose _ ⟨(R k,B k),⟨hR' (mem_range_self k),mem_range_self k⟩,rfl⟩
  refine (dist_triangle W (R+B) (U+B)).trans_lt ?_
  rw [dist_add_right]
  exact (add_lt_add he' hRU).trans_eq (add_halves ε)

theorem directions_of_closure (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) {L : Submodule ℝ (X Ω)}
    (hp : ∀ b ∈ Ioo (0:ℝ) T, L ≤ directions (family K ν b y F w))
    (hx : energy Ω v ∈ DiskControl.space L) : v ∈ directions (family K ν T y F w) := by
  intro U hU A
  exact closure_minimal (s := family K ν T y F w)
    (t := (fun R => R + A • ContinuousMap.const K v) ⁻¹' closure (family K ν T y F w))
    (fun _ h => coast_translation dom hν hT hf hp hx h A)
    (isClosed_closure.preimage (continuous_id.add continuous_const)) hU

/-- Available strong translations already contain every strong vector
in their closure in energy. -/
theorem closed_energy (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (hx : energy Ω v ∈ DiskControl.space (FixedWall.translations ν T F w)) :
    v ∈ FixedWall.translations ν T F w := by
  intro l d hl hd ht K _ _ y
  exact directions_of_closure dom hν hd (FixedWall.shift hl hd.le ht hf)
    (fun b hb => FixedWall.translations_le hl hb.1 (by linarith [hb.2]) y) hx

/-- Time-dependent forces enter only through their values. The same
comparison controls work for every member of the compact parameter family. -/
theorem translation_return (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    {Y : Motion Ω} {S s : ℝ} (hS : 0 < S) (h : Path dom Y S)
    (h₀ : state dom (Y.q 0) ∈ FixedWall.translations ν T F w)
    (h₁ : state dom (Y.q S) ∈ FixedWall.translations ν T F w)
    (hf' : ∀ t ∈ Icc 0 S, SingleControl.Energy.drive dom Y t ∈ FixedWall.translations ν T F w)
    (hs : s ∈ Icc 0 S) (hv : v ∈ FixedWall.translations ν T F w) :
    evolution h.rich hs v ∈ FixedWall.translations ν T F w :=
  FixedWall.of_comparison dom hν hf (return_comparison hS hs h₀ h₁ (h.along hS hf') hv
    ((response h.rich hs v).pair h.rich hs))

theorem one_stable (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (kind : Forcing) (w : ι → X Ω) :
    Stable dom (identity Ω) kind (FixedWall.translations ν T F w) := by
  intro S hS Y h _ h₀ h₁ hf' s hs x y hxy hx
  rw [(graph_one h hs x y).mp hxy]
  exact translation_return dom hν hf hS h h₀ h₁ hf' hs hx

theorem energy_stable (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (kind : Forcing) (w : ι → X Ω) :
    Stable dom (energy Ω) kind (DiskControl.space (FixedWall.translations ν T F w)) := by
  intro S hS Y h _ h₀ h₁ hf' s hs x y hxy hx
  rw [(graph_zero h hs x y).mp hxy]
  have hi := closed_energy dom hν hf h₀
  have he := closed_energy dom hν hf h₁
  let T' := FixedWall.translations ν T F w
  refine closure_minimal (s := (T'.map (energy Ω).toLinearMap : Set (Solenoidal Ω)))
    (t := propagator h hs ⁻¹' (DiskControl.space T' : Set (Solenoidal Ω))) ?_
    ((Submodule.isClosed_topologicalClosure _).preimage (propagator h hs).continuous) hx
  rintro _ ⟨v,hv,rfl⟩
  change propagator h hs (energy Ω v) ∈ DiskControl.space T'
  rw [agreement]
  exact lift_mem (translation_return dom hν hf hS h hi he
    (fun t ht => closed_energy dom hν hf (hf' t ht)) hs hv)

end SingleControl.Energy
