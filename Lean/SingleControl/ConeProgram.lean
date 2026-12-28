module
public import SingleControl.ConeUniform
public import SingleControl.PulseFamily

/-! # Compact families of effective boundary traces -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Topology SingleControl.Pulse
open scoped ENNReal
set_option maxHeartbeats 800000

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {q w : α → ℝ}
  {ν : Measure ℝ} [IsFiniteMeasure ν] {U : Set ℝ} {ε : ℝ}
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]

theorem generator_iff {u : Lp ℝ 2 μ} :
    u ∈ generators μ q w ↔ ∃ (A : ℝ) (b : ℝ → ℝ) (hb : Shape b),
      0 < A ∧ ⇑u =ᵐ[μ] fun y => A * w y * hb.M (A * q y) := by
  constructor
  · rintro ⟨A,hA,b,hb,c,hc⟩
    refine ⟨A,b,hb,hA,?_⟩
    filter_upwards [hc] with y hy
    rw [hy,hb.moment_eq]
  · rintro ⟨A,b,hb,hA,he⟩
    exact ⟨A,hA,b,hb,hb.cells,he⟩

/-- The approximation in the last paragraph of Section A.6. The list
is an actual program of pulse shapes and amplitudes. The indicated
time-dependent sum is its effective tangential correction. -/
theorem program {D : K → Lp (Lp ℝ 2 μ) 2 ν} (hc : Continuous D)
    (hd : ∀ p, ∀ᵐ t ∂ν, D p t ∈ (boundary μ q w).carrier)
    (hU : IsOpen U) (hu : ∀ᵐ t ∂ν, t ∈ U) (hε : 0 < ε) :
    ∃ (m : ℕ) (P : Program K m) (x : Fin m → Lp ℝ 2 μ)
      (B : Set ℝ) (V : K → Lp (Lp ℝ 2 μ) 2 ν),
      (∀ j, 0 < P.base.A j) ∧
      (∀ j, ⇑(x j) =ᵐ[μ] fun y => P.base.A j * w y * (P.base.valid j).M (P.base.A j * q y)) ∧
      IsCompact B ∧ B ⊆ U ∧
      (∀ p j, ContDiff ℝ (⊤ : ℕ∞) (P.g p j)) ∧ (∀ p j, tsupport (P.g p j) ⊆ B) ∧
      (∀ j k, Continuous (fun z : K × ℝ => iteratedDeriv k (P.g z.1 j) z.2)) ∧
      Continuous V ∧ (∀ p, ‖D p - V p‖ < ε) ∧
      ∀ p, ⇑(V p) =ᵐ[ν] fun t => ∑ j, P.g p j t • x j := by
  classical
  obtain ⟨m,x,g,G,B,V,hx,hG,hB,hBU,hg,hs,ht,hj,hc',he,hv⟩ :=
    Time.uniform (S := generators μ q w) hc hd hU hu hε
  choose A b hb hA hm using fun j => generator_iff.mp (hx j)
  let L : ListData m := ⟨b,hb,A,fun _ _ => 0,G,hG,fun _ _ => ⟨le_rfl,hG⟩⟩
  have hj' (j : Fin m) (t : ℝ) : Continuous (fun p => g p j t) := by
    have h : Continuous (fun z : K × ℝ => g z.1 j z.2) := by simpa using hj j 0
    exact h.comp (continuous_id.prodMk continuous_const)
  exact ⟨m,⟨L,g,hg,hj'⟩,x,B,V,hA,hm,hB,hBU,hs,ht,hj,hc',he,hv⟩


end SingleControl.Cone
