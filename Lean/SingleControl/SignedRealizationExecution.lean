module
public import SingleControl.SignedRealizationRectangles

/-! # Velocity impulses on the common clock -/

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

theorem Window.clear (o : OutsideData m q e a r₀)
    (band : Band f Ω E δ R) (hY : ProfileLift p Y) (hc : Cut.Clears m)
    (hr : 0 < r) (hT : 0 < T) (hκ : κ ∈ Ioo (0:ℝ) 1) (hcut : κ < r*T*q.m)
    (hε : 0 < ε) (hM : 0 < M) (hm : q.MetricBound R M)
    (W : List (Leg q.levels)) (hw : InverseTest I B q.levels κ ε W)
    (b : Coeff I) (hb : ∀ l ∈ b, l.1 ∈ F) (hp : SmallProbes dom B q.levels b κ T)
    (ht : travel dom p b * T ≤ r₀*(r*T)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ Cut.initial m.flow (closure Ω) (r*T*h),
      Clear dom p (W.map (q.run e a band h)) b h T (1+23*M) x := by
  obtain ⟨K,hK,_,hk,hW⟩ := Signed.enlarge isOpen_Ioo isCompact_empty (empty_subset _) W
  obtain ⟨ρ,hρ,hi⟩ := q.central e a band m hk hK hY hr hT hκ hcut hε hM hm W
    (fun i v hv => hw i v (hk hv)) b (fun i v hv => hp i v (hk hv))
  filter_upwards [hi,outside_list o band hc (mul_pos hr hT) hρ hk hW b hb hT ht,
    eventually_small] with h hin hout hh
  intro x hx
  by_cases he : Signed.Incident B K ρ x
  · obtain ⟨i,v,d,hv,hd,rfl⟩ := he
    obtain ⟨y,hy,h₁,h₂⟩ := hin i _ hv _ hd hx
    exact ⟨y,hy,h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hh.1.le),h₂⟩
  obtain ⟨y,hy,h₁,h₂⟩ := hout x hx he
  exact ⟨y,hy,h₁.trans (le_mul_of_one_le_left hh.1.le (by linarith)),h₂⟩

theorem Clear.back (he : Clear dom p A₁ b h T M x) :
    dist (Signed.waves A₁.reverse x) x ≤ M*h ∧
    shortTracks dom p h (Reversal.inlet c)ᶜ (times T b) (Signed.waves A₁.reverse x) := by
  obtain ⟨y,hy,hd,ht⟩ := he
  have h : Signed.waves A₁.reverse x = y := hy.finish
  rw [h]
  exact ⟨hd,ht⟩

theorem Clear.wave (he : Clear dom p A₁ b h T M x) :
    ∃ y, Walk (-1) (Reversal.inlet c)ᶜ A₁.reverse x y :=
  he.imp (fun _ h => h.1)

theorem clear_schedule (hb : ∀ k, 0 < b₀ k) (hh : 0 < h) (ht : 0 < T)
    (he : ∀ x ∈ D, Clear dom p A₁ (retreat b₀) h T M x) :
    path_clear dom p (Signed.waves A₁.reverse '' D) (schedule F b₀ (T*h)) := by
  apply schedule_clear hb hh ht
  rintro _ ⟨x,hx,rfl⟩
  exact (he _ hx).back.2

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

theorem probe_distance (dom : Domain Ω Γ) (p : Densities c) {I : Law p} {F : Finset (Probe I)} (b₀ : ↥F → ℝ)
    (hT : T ∈ Ioo (0:ℝ) 1) (hh : 0 < h) (hb : travel dom p (retreat b₀) ≤ 1)
    (x : Plane) :
    dist (advance dom p (schedule F b₀ (T*h)) x) x ≤ h := by
  let y := advance dom p (schedule F b₀ (T*h)) x
  have hd : dist (probeWalk dom p h (times T (retreat b₀)) y) y ≤ travel dom p
      (times T (retreat b₀))*h := traces_end (traces_distance dom p _ hh y)
  rw [probeWalk,times_retreat,travel_times dom p _ hT.1,show walk dom p _ y = x
    from walk_advance _ _,dist_comm] at hd
  exact hd.trans (mul_le_of_le_one_left hh.le
    ((mul_le_of_le_one_right (travel_nonneg _ _ _) hT.2.le).trans hb))

theorem wave_distance (hα : α ∈ Ioc (0:ℝ) 1) (hT : T ∈ Ioo (0:ℝ) 1)
    (hh : 0 < h) (hc : ∀ y ∈ Cut.initial m.flow (closure Ω) (α*T*h),
      Clear dom p A₁ b h T M y)
    (hx : Signed.forward_waves A₁ x ∈ Cut.initial m.flow Ω (α*T*h)) :
    dist (m.flow.Φ (α*T*h) (Signed.forward_waves A₁ x)) x ≤ (m.A+M)*h := by
  have hd := (hc _ (show Signed.forward_waves A₁ x ∈
    Cut.initial m.flow (closure Ω) (α*T*h) from fun t ht => subset_closure (hx t ht))).back.1
  rw [Signed.waves_left,dist_comm] at hd
  have he := short_dist m.flow (α*T) hh (Signed.forward_waves A₁ x)
    (right_mem_Icc.mpr zero_le_one)
  rw [short_end,abs_of_pos (mul_pos hα.1 hT.1)] at he
  have hA : 0 ≤ m.A := (norm_nonneg _).trans (m.flow.bounded 0)
  rw [add_mul]
  exact (dist_triangle _ _ _).trans (add_le_add (he.trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hA
      ((mul_le_of_le_one_right hα.1.le hT.2.le).trans hα.2)) hh.le)) hd)

theorem survivor_distance (hα : α ∈ Ioc (0:ℝ) 1) (hT : T ∈ Ioo (0:ℝ) 1)
    (hh : 0 < h) (hb : travel dom p (retreat b₀) ≤ 1)
    (hc : ∀ y ∈ Cut.initial m.flow (closure Ω) (α*T*h),
      Clear dom p A₁ ([] : Coeff I) h T M y)
    (hc' : ∀ y ∈ Cut.initial m.flow (closure Ω) (T*h),
      Clear dom p A₂ (retreat b₀) h T M y)
    (hx : x ∈ twoSurvivors dom m A₁ A₂ α b₀ T h) :
    dist (delivery dom m A₁ A₂ α b₀ T h x) x ≤ ((m.A+M)+1+(m.A+M))*h := by
  let y := m.flow.Φ (α*T*h) (Signed.forward_waves A₁ x)
  let z := advance dom p (schedule F b₀ (T*h)) y
  have h₁ : dist y x ≤ (m.A+M)*h := wave_distance hα hT hh hc hx.1
  have h₂ : dist z y ≤ h := probe_distance dom p b₀ hT hh hb y
  have h₃ := wave_distance (α := 1) (m := m) (A₁ := A₂) (b := retreat b₀)
    (M := M) ⟨zero_lt_one,le_rfl⟩ hT hh (by rw [one_mul];exact hc') (x := z)
    (by rw [one_mul];exact hx.2)
  rw [one_mul] at h₃
  rw [add_mul,add_mul (_ + M),one_mul]
  exact (dist_triangle4 _ z y _).trans (add_le_add (add_le_add h₃ h₂) h₁)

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

/-- The precise motion, the common duration, and the induced linear
operator for all initial vorticities at once. -/
structure Execution (dom : Domain Ω Γ) (p : Densities c) (I : Law p) (Y : H Ω)
    (S : Set Plane) (G : Plane → Plane) (v : Cut.Passage Ω) (h M duration : ℝ) : Prop where
  transport : Signed.Transports v G S
  kick : Mesh.Kick dom c Y I.φ (v.operator dom.isOpen) (-duration) duration
  moves : Calibration.Moves (closure Ω) S G h M
  step : Motion.Step Ω S v.active G (M*h)
  acts : ∀ z : Scalar Ω, Motion.Moves S v.active G z (v.operator dom.isOpen z)

def moveBound (m : Cut.OutwardLift p Y) (M : ℝ) := (m.A+M)+1+(m.A+M)

theorem execute {A₁ A₂ : List (Action (q.wall e a) f Ω)}
    (band : Band f Ω E δ R) (hY : ProfileLift p Y) (hh : 0 < h)
    (hcut : Cut.realizes m dom) (hα : α ∈ Ioc (0:ℝ) 1) (hT : T ∈ Ioo (0:ℝ) 1)

    (hb : ∀ k, 0 < b₀ k) (ht : travel dom p (retreat b₀) ≤ 1)
    (hc : ∀ y ∈ Cut.initial m.flow (closure Ω) (α*T*h),
      Clear dom p A₁ ([] : Coeff I) h T M y)
    (hc' : ∀ y ∈ Cut.initial m.flow (closure Ω) (T*h),
      Clear dom p A₂ (retreat b₀) h T M y)
    (hN : 1 ≤ N) (hm : moveBound m M ≤ N) :
    ∃ v : Cut.Passage Ω, Execution dom p I Y (twoSurvivors dom m A₁ A₂ α b₀ T h)
      (delivery dom m A₁ A₂ α b₀ T h) v h N ((α+1)*T*h) := by
  obtain ⟨v,hv,hk⟩ := both_kick (A := A₁) (A' := A₂)
    (a₀ := a) (B := B) (ho := isOpen_Ioo) (hi := q.sub.trans e.inside)
    hY band hcut (mul_pos (mul_pos hα.1 hT.1) hh) (mul_pos hT.1 hh)
    (fun _ hx => (hc _ hx).wave) (fun _ hx => (hc' _ hx).wave)
    (schedule_eligible hb (mul_pos hT.1 hh).le) (clear_schedule hb hh hT.1 hc')
  have he := calibrated_moves hv band.regular hN (fun x hx =>
    (survivor_distance hα hT hh ht hc hc' hx).trans (mul_le_mul_of_nonneg_right hm hh.le))
  rw [show (α+1)*T*h = α*T*h + T*h by ring]
  exact ⟨v,hv,hk,he.1,he.2,transported hv dom.isOpen⟩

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

theorem travel_retreat (dom : Domain Ω Γ) (p : Densities c) {I : Law p} {F : Finset (Probe I)} {b₀ : ↥F → ℝ} (hb : ∀ k, 0 < b₀ k) :
    travel dom p (retreat b₀) = ∑ k : ↥F, b₀ k * (motion dom p k.val).bounded.choose := by
  simp only [travel,retreat,List.map_map,List.map_reverse,List.sum_reverse,Function.comp_def,
    abs_of_pos (hb _),Finset.sum_map_toList]

def Affordable (dom : Domain Ω Γ) (B : Inlet.Band p t) (K : Set ℝ)
    (b₀ : ↥F → ℝ) (g r₀ : ℝ) :=
  travel dom p (retreat b₀) ≤ 1 ∧ travel dom p (retreat b₀) ≤ r₀ ∧
  ∀ T > 0, SmallProbes dom B K (retreat b₀) (T*g/4) T

theorem finite_budget {P : Type} [Fintype P] {A : P → ℝ}
    (hA : ∀ k, 0 < A k) (hC : 0 < C) :
    ∃ D : P → ℝ, (∀ k, 0 < D k) ∧
      ∀ b : P → ℝ, (∀ k, b k < D k) → ∑ k, b k*A k ≤ C := by
  let n := (Fintype.card P:ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have ht : 0 < C/(n+1) := by positivity
  refine ⟨fun k => C/(n+1)/A k,fun k => div_pos ht (hA k),?_⟩
  intro b hb
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun k _ => ((lt_div_iff₀ (hA k)).mp (hb k)).le)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  exact he.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    ht.le).trans_eq (mul_div_cancel₀ _ (by positivity : n+1 ≠ 0)))

theorem Window.probe_budget (q : Window B U u) (e : Persistent dom B F U)
    (hg : 0 < g) (hr : 0 < r₀) :
    ∃ D : ↥F → ℝ, (∀ k, 0 < D k) ∧ ∀ b : ↥F → ℝ, (∀ k, 0 < b k) →
      (∀ k, b k < D k) → Affordable dom B q.levels b g r₀ := by
  let := Classical.choice (finite_branches B)
  let S (k : ↥F) := ⋃ i, (inputs dom B F k i) '' Icc q.left q.right
  have hs (k : ↥F) : IsCompact (S k) := isCompact_iUnion fun i =>
    isCompact_Icc.image_of_continuousOn
      ((B.probe_continuous i (V_continuous dom p k.val).continuousOn).mono
        (q.inside.trans e.inside))
  choose N hN using fun k => (hs k).exists_bound_of_continuousOn (f := id) continuousOn_id
  let A (k : ↥F) := |N k| + |(motion dom p k.val).bounded.choose| + 1
  have hA (k) : 0 < A k := by unfold A; positivity
  obtain ⟨D,hD,hd⟩ := finite_budget hA (lt_min zero_lt_one (lt_min hr
    (by positivity : 0 < g/256)))
  refine ⟨D,hD,?_⟩
  intro b hb hb'
  have h := hd b hb'
  have ht : travel dom p (retreat b) ≤ ∑ k, b k*A k := by
    rw [travel_retreat dom p hb]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (by unfold A; linarith [abs_nonneg (N k)])) (hb k).le
  rw [le_min_iff,le_min_iff] at h
  refine ⟨ht.trans h.1,ht.trans h.2.1,?_⟩
  intro T hT i v hv z hz
  have hv' (k : ↥F) : ‖inputs dom B F k i v‖ ≤ A k := by
    have hm : inputs dom B F k i v ∈ S k := mem_iUnion.mpr ⟨i,v,Ioo_subset_Icc_self hv,rfl⟩
    exact (hN k _ hm).trans ((le_abs_self _).trans
      (by unfold A; linarith [abs_nonneg (motion dom p k.val).bounded.choose]))
  have he := (Finset.sum_le_sum (s := Finset.univ)
    fun k _ => mul_le_mul_of_nonneg_left (hv' k) (hb k).le).trans_lt
      (h.2.2.trans_lt (by linarith : g/256 < g/128))
  rw [vectors_retreat] at hz
  have hh := PacketCut.probe_bound (fun k => (hb k).le) he (Or.inr hz)
  linarith [mul_lt_mul_of_pos_left hh hT]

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

variable {ξ : ℝ}

theorem empty_probes (dom : Domain Ω Γ) (B : Inlet.Band p t) (K : Set ℝ)
    (hκ : 0 < κ) (T : ℝ) : SmallProbes dom B K ([] : Coeff I) κ T := by
  intro i v hv z hz
  have he := hz.bound
  simp [vectors] at he
  simp [he]; positivity

theorem Window.two_clear [Live I B j U] (o : OutsideData m q e a r₀)
    (band : Band f Ω E δ R) (hY : ProfileLift p Y) (hc : Cut.Clears m)
    (hN : 0 < N) (hn : q.MetricBound R N)
    (hr : (q.data e j).Ready K α b₀ g r M ξ) (hpr : Affordable dom B q.levels b₀ g r₀)
    (hs : PacketCut.Scale τ l Q α q.m g r M T) (hl : 0 < l) (he : 0 < ε)
    (hw : InverseTest I B q.levels (l*T^7/4) ε W)
    (hv : InverseTest I B q.levels (T*g/4) ε G') :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∀ x ∈ Cut.initial m.flow (closure Ω) (α*T*h),
        Clear dom p (W.map (q.run e a band h)) ([] : Coeff I) h T (1+23*N) x) ∧
      (∀ x ∈ Cut.initial m.flow (closure Ω) (T*h),
        Clear dom p (G'.map (q.run e a band h)) (retreat b₀) h T (1+23*N) x) := by
  have ht := hs.pos
  have hg := hr.dp
  have hα := hr.ap
  have hm : 10*g < q.m := hr.dm
  have hκ : l*T^7/4 ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,by linarith [hs.clear,mul_lt_mul_of_pos_left hr.rp.2 ht,hs.low]⟩
  have hf : l*T^7/4 < α*T*q.m := by
    linarith [hs.thin,hs.cut,show 0 < l*T^7 by positivity]
  have hκ' : T*g/4 ∈ Ioo (0:ℝ) 1 := ⟨by positivity,by linarith [hs.low]⟩
  have hv' : T*g/4 < 1*T*q.m := by
    linarith [mul_lt_mul_of_pos_left hm ht,mul_pos ht hg]
  have h₁ := Window.clear o band hY hc hα ht hκ hf he hN hn W hw ([] : Coeff I)
    (by simp) (empty_probes dom B _ hκ.1 T) (by
      simp only [travel,List.map_nil,List.sum_nil,zero_mul]
      exact (mul_pos o.middle.1 (mul_pos hα ht)).le)
  have h₂ := Window.clear o band hY hc zero_lt_one ht hκ' hv' he hN hn G' hv (retreat b₀)
    (by
      intro z hz
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hz
      exact k.property)
    (hpr.2.2 T ht) (by rw [one_mul]; exact mul_le_mul_of_nonneg_right hpr.2.1 ht.le)
  rw [one_mul] at h₂
  exact h₁.and h₂

end

end SingleControl.SignedRealization
