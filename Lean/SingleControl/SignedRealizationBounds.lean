module
public import SingleControl.SignedRealizationControls

/-! # Uniform bounds for retained signed cells -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Law p} {F : Finset (Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {q : Window B U u} {e : Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

variable {r₀ : ℝ} {o : OutsideData m q e a r₀}

variable {ξ H₁ : ℝ}

variable {ι : Type} {A₀ : ι → ℝ → ℝ} {μ₀ : ℝ → ℝ} {C₀ : Inlet.Fibre p t → Prop}

variable {ψ φ : ℝ → ℝ}

variable {b₁ : ℝ → ℝ} {p₁ : Calibration.Preparation b₁}
  {r₁ R₁ gain B₁ B₂ O : ℝ} {V : Plane → Plane}

open Signed MeasureTheory
variable {χ : ℝ → ℝ} {k : ℤ} {K₀ : Set ℝ}

theorem cell_size (hθ : 0 < θ) (hL : θ + c.L < L)
    (hk : K ⊆ q.levels) (e : Persistent dom B F U)
    (hl : 0 < l) (hb : ∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q)
    (hM : 0 ≤ M) (hm : ∀ s ∈ Ico (0:ℝ) L, |ψ s| ≤ M)
    (G : LevelGrid K₀ K h) (i : Inlet.Fibre p t) (hcell : k ∈ G.cells) :
    |∫ s in cellRegion θ B h i k, ψ s| ≤ (2*(Real.pi/l)*M)*h := by
  have hi := hk.trans (q.sub.trans e.inside)
  have he {s : ℝ} := cell_dist (s := s) B i θ hi hl (fun v hv => (hb i v hv).1) G.pos (G.keep _ hcell)
  exact cell_upper G.pos (by positivity) hM (fun _ hs => he hs)
    (fun s hs => hm _ (region_inside hθ hL ((G.keep _ hcell).trans hi) i hs))

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Law p} {F : Finset (Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {q : Window B U u} {e : Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

variable {r₀ : ℝ} {o : OutsideData m q e a r₀}

variable {ξ H₁ : ℝ}

variable {ι : Type} {A₀ : ι → ℝ → ℝ} {μ₀ : ℝ → ℝ} {C₀ : Inlet.Fibre p t → Prop}

variable {ψ φ : ℝ → ℝ}

variable {b₁ : ℝ → ℝ} {p₁ : Calibration.Preparation b₁}
  {r₁ R₁ gain B₁ B₂ O : ℝ} {V : Plane → Plane}

open Signed MeasureTheory
variable {χ : ℝ → ℝ} {k : ℤ} {K₀ : Set ℝ}

theorem live_floor (q : Window B U u) (e : Persistent dom B F U) 
    (hc : IsCompact K) (hk : K ⊆ q.levels) (j : Inlet.Fibre p t) [Live I B j U] :
    ∃ z > 0, ∀ v ∈ K, z ≤ |I.φ (B.a j v)| := by
  by_cases hK : K.Nonempty
  · have hcont : ContinuousOn (fun v => |I.φ (B.a j v)|) K :=
      (I.trace.smooth.continuous.comp_continuousOn
        ((B.smooth j).continuousOn.mono (hk.trans (q.sub.trans e.inside)))).abs
    obtain ⟨v,hv,hm⟩ := hc.exists_isMinOn hK hcont
    have hn : I.φ (B.a j v) ≠ 0 := left_ne_zero_of_mul
      (left_ne_zero_of_mul (Live.nz (I := I) (B := B) (j := j) v (q.sub (hk hv))))
    exact ⟨_,abs_pos.mpr hn,fun _ h => hm h⟩
  exact ⟨1,zero_lt_one,fun v hv => (hK ⟨v,hv⟩).elim⟩

theorem cell_bounds [Live I B j U] (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hθ : 0 < θ) (hL : θ + c.L < L) (hk : K ⊆ q.levels) (hc : IsCompact K)
    (hp : tsupport ψ ⊆ B.a j '' q.levels) (hs : ContDiff ℝ ∞ ψ)
    (prep : Calibration.Preparation b₁) (ht : 0 < τ) (ha : τ < Real.pi)
    (hχ : ShapeJet χ τ M) (hl : 0 < l) (hQ : 0 < Q)
    (hb : ∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q) :
    ∃ r > 0, ∃ R > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ G : LevelGrid K₀ K h,
      GridControls I f θ B χ (testTrace f θ dom B F j u ψ) prep r R G (q.data e j).C := by
  obtain ⟨z,hz,hz'⟩ := live_floor q e hc hk j
  obtain ⟨Z,hZ,hφ⟩ := periodic_jet f.length (a.smooth _ I.trace)
    (fullTrace_periodic f θ I.φ)
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨m,hm,_,_,hm'⟩ := prep.mass_bounds (abs_nonneg A)
  obtain ⟨N,hN,hg⟩ := periodic_jet f.length (a.smooth _ (Inlet.inlet_trace p))
    (fullTrace_periodic f θ p.u)
  obtain ⟨P,hP,hp'⟩ := Pulse.Cylinder.periodic_bound f.length
    (copy_smooth q e a hp hs).continuous (fullTrace_periodic _ _ _)
  let r := min m (min z (τ/2/N))
  let R := 1 + Real.pi + P + Q + (Real.pi/l) + 2*(Real.pi/l)*P + Z*(Real.pi/l)
  have hφP : 0 < Z*(Real.pi/l) := by positivity
  have hr : 0 < r := lt_min hm (lt_min hz (by positivity))
  have hh₁ : 0 < Real.pi/l := by positivity
  have hh₂ : 0 ≤ 2*(Real.pi/l)*P := by positivity
  have hpi := Real.pi_pos
  have hR : 1 ≤ R := by unfold R;linarith
  have hR' : P ≤ R := by unfold R;linarith
  have hK := hk.trans (q.sub.trans e.inside)
  refine ⟨r,hr,R,zero_lt_one.trans_le hR,Eventually.of_forall fun h G =>
    ⟨⟨hR,by unfold R;linarith,fun s _ => (hp' s).trans hR'⟩,?_⟩⟩
  intro i k hcell
  have hv := G.keep _ hcell (level_center G.pos k)
  have hk' := (G.keep _ hcell).trans hK
  have hd : cellSlope f θ B h i k ∈ Icc l Q := by
    rw [cellSlope,cellCenter,branch_slope a (hK hv)]
    exact hb _ _ hv
  have hm₁ : |meshLevel h k| ≤ |A| := (hA _ hv).trans (le_abs_self A)
  have hd' (s) (h₀ : s ∈ cellRegion θ B h i k) := 
    cell_dist B i θ hK hl (fun v hv => (hb i v hv).1) G.pos (G.keep _ hcell) h₀
  refine ⟨cell_measured _ _ _ hk',fun s h₀ => ?_,fun hsel => ⟨?_,G.pos,hr,hl.trans_le hd.1,
    hd.2.trans (by unfold R;linarith),(min_le_left _ _).trans (hm' _ hm₁).1,
    ?_,?_,?_⟩⟩
  · exact (cell_dist B i θ hK hl (fun v hv => (hb i v hv).1) G.pos (G.keep _ hcell) h₀).trans
      (mul_le_mul_of_nonneg_right (by unfold R;linarith) G.pos.le)
  · intro s hs
    refine (hφ.diff s _).trans ((mul_le_mul_of_nonneg_left (hd' s hs) hZ.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold R;linarith) G.pos.le
  · have hσ := (stable_window e q j).rigid ((class_eq e q).mp hsel)
    rw [cellCenter,copy_profile q e a hsel (hk hv),abs_mul]
    obtain ⟨d,hd⟩ := hσ
    have hσ' : |copySign B j i u| = 1 := by rcases hd.orientation with h|h <;> simp [h]
    rw [hσ',one_mul,Aligned.branch,a.exact_trace (Aligned.interior B j (hK hv))]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hz' _ hv)
  · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) G.pos.le).trans
      (cell_lower a hθ hL G.pos ht ha hχ hN hg hk' i)
  exact (cell_size hθ hL hk e hl hb hP (fun s _ => hp' s) G i hcell).trans
    (mul_le_mul_of_nonneg_right (by unfold R;linarith) G.pos.le)

end

end SingleControl.SignedRealization
