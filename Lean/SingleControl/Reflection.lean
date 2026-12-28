module
public import SingleControl.GeneralTraceEndpoint
public import SingleControl.ConstantCurl
public import SingleControl.WallDomain

/-! # From finite-list availability to steering and the constant-curl test

The list formulation compares terminal velocities in H¹. A single member,
viscosity one, and continuity of the curl map suffice for steering.
-/

@[expose] public noncomputable section
namespace SingleControl.Reflection
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ : ℝ → ℝ}

/-- Terminal tangential velocity of the variational flow for a normal
amplitude vanishing at T and an independently specified vorticity input. -/
def Terminal (dom : Domain Ω Γ) (Y : H Ω) (ν T : ℝ) (x : Solenoidal Ω)
    (f : Reset.Drive Ω T) (α : ℝ → ℝ) (g : Signals c T) (y : X Ω) : Prop :=
  ∃ C, ∃ l : VelocityInterpolation Ω C, ∃ v U,
    Solution l ν x.val (fun t => α t • Y) f (wallSignal dom c T g) v U ∧ U T = val Ω y

/-- One family works for all initial states and forces. The parameter
spaces for fluid data and the coefficients are independent. -/
def AvailableList (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    {n : ℕ} (P : Fin n → ℝ → ℝ) : Prop :=
  ∀ ν T η ε : ℝ, 0 < ν → 0 < T → 0 < η → 0 < ε →
  ∀ (K L : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace L] [CompactSpace L] [T2Space L],
  ∀ (X₀ : C(K,Solenoidal Ω)) (f : C(K,Reset.Drive Ω T))
    (A : L → ℝ → ℝ) (D : Fin n → L → ℝ → ℝ),
    (∃ I, Cone.Background T T I A) → (∀ i, ∃ J, Cone.Background T T J (D i)) →
    ∃ B : L → ℝ → ℝ, (∃ J, Cone.Background T T J B) ∧
      (∀ i, Pulse.primitive (B i) T = Pulse.primitive (A i) T) ∧
      (∀ i t, |Pulse.primitive (B i) t - Pulse.primitive (A i) t| < η) ∧
      ∀ k i, ∃ (g h : Signals c T) (u v : X Ω),
        JointTrace c φ (B i) g ∧
        (∀ᵐ t ∂time T, ⇑(h t) =ᵐ[Cone.Inlet.ds c]
          fun r => A i t * φ r + ∑ j, D j i t * P j r) ∧
        Terminal dom Y ν T (X₀ k) (f k) (B i) g u ∧
        Terminal dom Y ν T (X₀ k) (f k) (A i) h v ∧ ‖u - v‖ < ε

/-- Local saturation in arclength coordinates. The harmonic lift exists
and is unique for each pair of densities. -/
def LocalSaturation (dom : Domain Ω Γ) (p : Densities c) (φ : ℝ → ℝ) : Prop :=
  ∃ Y : H Ω, ProfileLift p Y ∧ ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < c.L ∧
    (∀ r ∈ Ioo a b, deriv p.u r ≠ 0) ∧
    ∀ n : ℕ, ∀ P : Fin n → ℝ → ℝ,
      (∀ j, ContDiff ℝ ∞ (P j) ∧ HasCompactSupport (P j) ∧ tsupport (P j) ⊆ Ioo a b) →
      AvailableList dom c Y φ P

private theorem Terminal.read {T : ℝ} {x : Solenoidal Ω} {f : Reset.Drive Ω T}
    {α : ℝ → ℝ} {g : Signals c T} {y : X Ω} (h : Terminal dom Y 1 T x f α g y) :
    Reads dom Y x f α g (curl Ω y) := by
  obtain ⟨C, l, v, U, hs, hu⟩ := h
  refine ⟨C, l, v, U, hs, ?_⟩
  change U T = val Ω (reconstruction dom.curl_bijective (curl Ω y))
  rwa [reconstruction_curl]

theorem AvailableList.single {q : ℝ → ℝ} (hY : ProfileLift p Y)
    (h : AvailableList dom c Y φ (fun _ : Fin 1 => q)) :
    Available dom c Y φ q := by
  intro d η ε hd hη hε K L _ _ _ _ _ _ X₀ f A D I J hA hD G hG
  obtain ⟨δ, hδ, hs⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (curl Ω) 0 from (curl Ω).continuous.continuousAt) ε hε
  obtain ⟨B, ⟨J', hB⟩, he, hb, hw⟩ :=
    h 1 d η δ one_pos hd hη hδ K L X₀ f A (fun _ => D) ⟨I,hA⟩ (fun _ => ⟨J,hD⟩)
  refine ⟨B, ⟨J', hB⟩, he, hb, ?_⟩
  intro k i g hg z w hz hw'
  obtain ⟨g', h', u, v, hg', hh, hu, hv, he'⟩ := hw k i
  have eqg : g' = g := by
    apply Lp.ext
    filter_upwards [hg', hg] with t ht ht'
    exact Lp.ext (ht.trans ht'.symm)
  have eqh : h' = G i := by
    apply Lp.ext
    filter_upwards [hh, hG i] with t ht ht'
    apply Lp.ext
    simpa only [Fin.sum_univ_one] using ht.trans (by simpa only [Fin.sum_univ_one] using ht'.symm)
  rw [eqg] at hu
  rw [eqh] at hv
  rw [hz.unique hu.read hY (hB.valid i).smooth.continuous hd.le,
    hw'.unique hv.read hY (hA.valid i).smooth.continuous hd.le, ← map_sub]
  simpa only [map_zero, dist_zero_right] using hs (show dist (u-v) 0 < δ by rwa [dist_zero_right])

theorem LocalSaturation.local_traces (h : LocalSaturation dom p φ) :
    ∃ Y : H Ω, ProfileLift p Y ∧ LocalTraces dom c Y φ := by
  obtain ⟨Y, hY, a, b, ha, hab, hb, _, hall⟩ := h
  refine ⟨Y, hY, Ioo a b, isOpen_Ioo, nonempty_Ioo.mpr hab, Ioo_subset_Ioo ha.le hb.le, ?_⟩
  intro q hq hc hs
  exact (hall 1 (fun _ => q) (fun _ => ⟨hq,hc,hs⟩)).single hY

/-- The two conclusions of (iii). The margin γ for the whole family is
chosen before the initial datum and force. Only the first clause imposes
exact finite observations. -/
def Steering (p : Densities c) (φ : ℝ → ℝ) : Prop :=
  Wall.Controls p φ ∧
  ∀ ν T b ε ζ : ℝ, 0 < ν → 0 ≤ b → b < T → 0 < ε → 0 < ζ →
    ∀ R : ℝ, 0 < R → ∀ V : Set (X Ω), V.Nonempty → IsCompact V →
    ∀ B : Set (Reset.Drive Ω T), B.Nonempty → IsCompact B →
    ∃ α : V → ℝ → ℝ, Wall.Family V T b ζ α ∧ ∃ γ < ε,
      ∀ x ∈ Solenoidal Ω, ‖x‖ ≤ R → ∀ f ∈ B, ∀ F : ℝ → H Ω,
        ⇑f =ᵐ[volume.restrict (Ioo 0 T)] F →
        ∀ v : V, ∃ y : X Ω, Wall.Ends p φ ν T x F (α v) y ∧ ‖y - v.val‖ ≤ γ

/-- (ii) implies (iii) for a possibly signed trace. -/
theorem LocalSaturation.steering (h : LocalSaturation dom p φ)
    (ht : Inlet.Trace c φ) (ho : Inlet.Overlap p φ) : Steering p φ := by
  obtain ⟨Y, hY, hl⟩ := h.local_traces
  obtain ⟨r, _, hr⟩ := ho
  have hn : ∃ y, φ y ≠ 0 := ⟨r, left_ne_zero_of_mul hr⟩
  refine ⟨GeneralTrace.controls hY ht hn hl, ?_⟩
  intro ν T b ε ζ hν hb hT hε hζ R _ V _ hV B _ hB
  obtain ⟨α, hα, γ, hγ, hf⟩ := GeneralTrace.simultaneous hY ht hn hl hν hb hT hε hζ R hV hB
  refine ⟨α, hα, γ, hγ, ?_⟩
  intro x hx hr f hf' F hF v
  obtain ⟨U,hU⟩ := hf x hx hr f hf' F hF
  exact ⟨U v, hU v⟩

/-- The explicit trace enjoys (iii) unconditionally. -/
theorem standard_steering (dom : Domain Ω Γ) (p : Densities c) : Steering p p.u := by
  refine ⟨Wall.theorem_2_2 Ω Γ dom c p, ?_⟩
  intro ν T b ε ζ hν hb hT hε hζ R _ V _ hV B _ hB
  obtain ⟨α, hα, γ, hγ, hf⟩ := Wall.one_boundary_profile_simultaneous dom p hν hb hT hε hζ R hV hB
  refine ⟨α, hα, γ, hγ, ?_⟩
  intro x hx hr f hf' F hF v
  obtain ⟨U,hU⟩ := hf x hx hr f hf' F hF
  exact ⟨U v, hU v⟩

/-- (iii) implies (iv), with the integral on the original time interval. -/
theorem Steering.from_rest (h : Steering p φ) (dom : Domain Ω Γ) :
    ∃ ν T : ℝ, 0 < ν ∧ 0 < T ∧
      ∃ (α : ℝ → ℝ) (u : Wall.Motion p φ ν T 0 α),
        ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo 0 T ∧
        (∫ t in (0:ℝ)..T, α t) = 0 ∧ u.U 0 = 0 ∧ ⟪u.U T, val Ω (Wall.KOne dom)⟫_ℝ ≠ 0 := by
  obtain ⟨α,u,ha,h₀,_,hp⟩ :=
    h.1.constant_curl_test dom (ν := 1) (ζ := 1) (T := 1) one_pos le_rfl one_pos one_pos
  exact ⟨1, 1, one_pos, one_pos, α, u, ha.smooth, ha.compact, ha.support, ha.zero, h₀, hp.ne'⟩

end SingleControl.Reflection
