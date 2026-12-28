module
public import SingleControl.SignedRealizationPlan

/-! # Signed source on the compensated physical clock -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization

section
open SingleControl.CollarWave SingleControl.Signed
open SingleControl.CollarWave SingleControl.Cone.Rough Planar.ArcControl SingleControl.Separate
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

open SingleControl.Cone.Passive
variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c} {I : Law p} {Y : H (interior A)}
    {L δ θ t h u τ T M N α gain lo hi B B₁ J O R D : ℝ}
    {K K₀ U : Set ℝ} {φ b ψ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f A E δ} {v₀ : Setup f c p I.φ}
    {B₀ : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B₀ F U} {q : Window B₀ U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior A) E δ R}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ}

open SingleControl.WavePacket SingleControl.WavePacket.Word
variable [Live I B₀ j U] {W G : List (Leg q.levels)} {η : ℕ → ℝ}
  {y : Cone.Rough.BoundaryData c}

open MeasureTheory Pulse
variable {K₁ s T₀ a₀ a₁ μ C γ κ C₀ C₁ C₂ R₁ R₂ : ℝ}
    {l : VelocityInterpolation (interior A) K₁} {x : Solenoidal (interior A)}
    {drive : Reset.Drive (interior A) T₀} {z : Cone.Rough.BoundaryData c}
    {B₂ D₂ : Cone.Rough.V (interior A) T₀ →L[ℝ] Load (interior A) T₀}
    {err : Calibration.Wall L} {u' r : Lp ℝ 2 (time T₀)} {α₀ β : ℝ → ℝ}
    {M₀ : Scalar (interior A) →L[ℝ] H (interior A)}
    {X : ℕ → Solenoidal (interior A)} {J' : ℕ → Reset.Drive (interior A) T₀}
    {U' : ℕ → Lp ℝ 2 (time T₀)}
    {B' : ℕ → Cone.Rough.V (interior A) T₀ →L[ℝ] Load (interior A) T₀}
    {α' β' : ℕ → ℝ → ℝ} {k : ℕ → ℕ} {σ : ∀ n, Fin (k n) → Slot}
    {z₀ : ℕ → Scalar (interior A)}

theorem GridPlan.answer_mesh
    (plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O)
    (g : ∀ n, GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D (η n))
    (ans : Calibration.Answer tube dom l s x drive y z u' r B₂ D₂ err)
    (d : ∀ n, Calibration.Measured dom l s γ κ C₀ C₁ C₂ R₁ R₂ (η n) μ (σ n) (X n) (J' n)
      y v₀.Y₀ (U' n) (α' n) (β' n) (B' n) (g n).Q (g n).packet (z₀ n))
    (hs : 0 < s) (hT : s < T₀) (ha : 0 ≤ a₀) (hb : a₁ ≤ T₀)
    (hB : Calibration.Channel v₀.Y₀ α₀ u' B₂ C)
    (hr : ⇑r =ᵐ[time T₀] (Ioc a₀ a₁).indicator β)
    (hM : ∀ w : Scalar (interior A), ⇑(M₀ w) =ᵐ[volume.restrict (interior A)]
      fun x => w x • vector (drift dom m α b₀ T gain x))
    (he : Transported D₂ (Calibration.window a₀ a₁ μ M₀ v₀.M))
    (hh : Tendsto η atTop (𝓝 0))
    (hn : ∀ n, a₀ + k n * η n = a₁)
    (ht : ∀ n i, (σ n i).stop ∈ Ioc (a₀+η n*i.val) (a₀+η n*i.val+η n))
    (hl : 0 ≤ R₁) (hl' : 0 ≤ R₂)
    (hi : Normalized tube dom z err η (fun n => (g n).packet))
    (hc : Continuous β) (hw : TendstoUniformlyOn β' β atTop (Icc a₀ a₁))
    (hx₀ : Tendsto (fun n => (X n).val) atTop (𝓝 x.val)) (hj : Tendsto J' atTop (𝓝 drive))
    (hu : Tendsto U' atTop (𝓝 u')) :
    Tendsto z₀ atTop (𝓝 ans.endValue) := by
  obtain ⟨H,_,hy⟩ := Calibration.profile_bound v₀.lift dom
  have hp : ∀ n, 0 < η n := fun n => (d n).cut.schedule.step
  have hh' : Tendsto η atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh,Eventually.of_forall hp⟩
  refine Calibration.answer_mesh ans d hs hT ha hb hy hB hr hM ?_ he hh hn ht hl hl'
    (fun n => (g n).step) (fun n => (g n).moves) (plan.expansion hp hh g)
    (hi.prefix hh' hn ht hc hw) hx₀ hj hu
  intro w
  filter_upwards [v₀.field.acts w,v₀.represents] with x hx hz
  rw [hx,hz]

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate
open scoped Topology ContDiff

open SingleControl.Cone.Passive
variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c} {I : Law p} {Y : H (interior A)}
    {L δ θ t h u τ T M N α l Q gain lo hi B B₁ J O R D : ℝ}
    {K K₀ U : Set ℝ} {φ b ψ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f A E δ} {v₀ : Setup f c p I.φ}
    {B₀ : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B₀ F U} {q : Window B₀ U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior A) E δ R}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ}

open SingleControl.WavePacket SingleControl.WavePacket.Word
variable [Live I B₀ j U] {W G : List (Leg q.levels)} {η : ℕ → ℝ}
  {y : Cone.Rough.BoundaryData c}
  {plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O}

/-- The physical limit test on centered data. All slots lie before
the common final free interval. -/
def CompactGrid : Prop :=
  ∀ {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c} {I : Law p}
    {L δ R t u τ : ℝ} {f : Frame L} {B₀ : Inlet.Band p t}
    {U : Set ℝ} {F : Finset (Probe I)}
    {q : Window B₀ U u} {e : Persistent dom B₀ F U} {j : Inlet.Fibre p t} [Live I B₀ j U]
    {ψ : ℝ → ℝ} (tube : Tube f A E δ) (v₀ : Setup f c p I.φ)
    (a : Aligned f c v₀.θ) (band : Band f (interior A) E δ R)
    (z : Cone.Rough.BoundaryData c),
    Inlet.Trace c (copies dom B₀ F j u ψ) →
    ⇑z =ᵐ[Cone.Inlet.ds c] copies dom B₀ F j u ψ →
    ∀ {b : ℝ → ℝ} {prep : Calibration.Preparation b}
      {m : Cut.OutwardLift p v₀.Y₀} {K : Set ℝ} {α : ℝ} {b₀ : ↥F → ℝ}
      {M N gain lo hi B J O : ℝ},
    GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O →
    ∀ {S η ε H : ℝ} (_l : VelocityInterpolation (interior A) H),
    0 < S → 0 < η → 0 < ε →
    ∀ {K₀ P : Type} [TopologicalSpace K₀] [CompactSpace K₀] [T2Space K₀]
      [TopologicalSpace P] [CompactSpace P] [T2Space P]
      (X : C(K₀,Solenoidal (interior A))) (drive : C(K₀,Reset.Drive (interior A) S))
      (A₀ D : P → ℝ → ℝ) (G : C(P,Signals c S)) (Z : C(K₀ × P,Scalar (interior A)))
      {I₀ J₀ : Set ℝ} {a₀ a₁ s : ℝ},
    Cone.Background S S I₀ A₀ → Cone.Background S S J₀ D →
    Continuous (fun x : P × ℝ => D x.1 x.2) → 1 ≤ O →
    (∀ y, ∀ t ∈ Icc 0 S, |D y t| ≤ O) →
    0 < a₀ → a₀ < a₁ → a₁ < s → s < S →
    I₀ ∪ J₀ ⊆ Ioo a₀ a₁ →
    (∀ y, ∀ᵐ t ∂time S, ⇑(G y t) =ᵐ[Cone.Inlet.ds c]
      fun r => A₀ y t * I.φ r + D y t * copies dom B₀ F j u ψ r) →
    (∀ k y u, JointWall.Reads dom v₀.Y₀ (X k) (drive k) (A₀ y) (G y) u ↔ u = Z (k,y)) →
    Calibration.TwoLimits dom v₀.Y₀ I.φ X drive A₀ D G Z a₀ a₁ η ε

theorem CompactGrid.onGrid (build : CompactGrid) : OnGrid := by
  intro A E Γ dom c p I L δ R t u τ f B₀ U F q e j _ ψ tube v₀ a band z hψ hz hplan
  apply Calibration.availability v₀.lift
  intro S η ε hS hη hε K₀ P _ _ _ _ _ _ X drive A₀ D G Z I₀ J₀ a₀ a₁ hA hD ha hb ht hj hg hread
  obtain ⟨H,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨w,hw⟩ := grid_preparation
  obtain ⟨hs,O,_,ho⟩ := grid_budget hD
  obtain ⟨m,K,α,b₀,M,N,gain,lo,hi,B,J,plan⟩ := hplan hw (max 1 O)
  obtain ⟨s,h₁,h₂⟩ := exists_between ht
  exact build tube v₀ a band z hψ hz plan l hS hη hε X drive A₀ D G Z hA hD hs
    (le_max_left _ _) (fun y t ht => (ho y t ht).trans (le_max_right _ _))
    ha hb h₁ h₂ hj hg hread


end

section
open SingleControl.CollarWave SingleControl.Signed
open SingleControl.CollarWave SingleControl.Cone.Rough Planar.ArcControl SingleControl.Separate
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

open SingleControl.Cone.Passive
variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c} {I : Law p} {Y : H (interior A)}
    {L δ θ t h u τ T M N α gain lo hi B B₁ J O R D : ℝ}
    {K K₀ U : Set ℝ} {φ b ψ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f A E δ} {v₀ : Setup f c p I.φ}
    {B₀ : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B₀ F U} {q : Window B₀ U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior A) E δ R}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ}

open SingleControl.WavePacket SingleControl.WavePacket.Word
variable [Live I B₀ j U] {W G : List (Leg q.levels)} {η : ℕ → ℝ}
  {y : Cone.Rough.BoundaryData c}

open MeasureTheory Pulse SingleControl.Clock
variable {S a₀ b₁ η ε H : ℝ} {K₃ P : Type}
    [TopologicalSpace K₃] [CompactSpace K₃] [T2Space K₃]
    [TopologicalSpace P] [CompactSpace P] [T2Space P]
    {A₀ β : P → ℝ → ℝ} {I₀ : Set ℝ} {n : ℕ} {σ : Fin n → Slot}

theorem GridTrial.timed_trial
    (g : GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D h)
    (plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O)
    (hT : 0 < T) (tm : Timing S a₀ b₁ h ((T^6*gain)*h) σ)
    (ha : Cone.Background S S I₀ A₀)
    (hd : Continuous (fun z : P × ℝ => β z.1 z.2))
    (hb : ∀ k, ∀ t ∈ Icc 0 S, |β k t| ≤ O)
    (hH : 0 ≤ H) (hB : ∀ k t, t ∈ Icc 0 S → |A₀ k t| ≤ H)
    (hη : 0 < η) (hε : 0 < ε)
    (hs : 2*(netCost a₀ b₁ ((α+1)*T*gain) (T^6*gain) b + n*(4*((T^6*gain)*h)^2)*H) < η/2)
    (X : C(K₃,Solenoidal (interior A))) (F₀ : C(K₃,Reset.Drive (interior A) S)) :
    let d := netCost a₀ b₁ ((α+1)*T*gain) (T^6*gain) b
    ∃ (Z : C(K₃ × P,Scalar (interior A))) (G G₀ : C(P,Signals c S)),
      Calibration.Trial dom c v₀.Y₀ I.φ X F₀ A₀ Z η ε ∧
      (∀ k, ∀ᵐ t ∂time S, G₀ k t = Clock.level S a₀ ((T^6*gain)*h) d σ (A₀ k) t • v₀.q) ∧
      (∀ k, ∀ᵐ t ∂time S, G k t = G₀ k t + extra b σ (Clock.weights σ (β k)) t • g.source.setup.q) ∧
      (∀ l k, Mesh.ReadsKicked dom v₀.Y₀ (X l) (F₀ l)
        (Clock.program S a₀ ((T^6*gain)*h) d σ b (A₀ k)) (G k) (ends σ) g.Q (Z (l,k))) := by
  have hg := plan.gain_pos
  have hα := plan.height.1
  intro d
  refine tm.trial v₀.lift I.trace I.nonzero g.source.smooth.continuous.measurable
    v₀.trace g.source.setup.trace prep ha hd ?_ hH hB rfl (by positivity) (by positivity)
    hη hε hs ?_ X F₀
  · intro k i x
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hb k _ (Ioo_subset_Icc_self (tm.inside i)))
      (abs_nonneg _)).trans (g.source.bound _)
  rw [mul_assoc ((α+1)*T) gain h]
  exact g.applied.executes.kick

end

section
open SingleControl.CollarWave SingleControl.Signed
open SingleControl.Clock
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open scoped ContDiff

open Planar.ArcControl SingleControl.JointWall SingleControl.Signed
open SingleControl.Cone.Passive
open SingleControl.Pulse.Cartesian.LocalPath (sampleFactor)
open SingleControl.Calibration (scaled scaled_eq Measured Channel Attempt)
variable {T a b s θ h ρ d κ R M C H₀ C₁ R₁ R₂ N P X₀ slope limit Δ η ε err : ℝ}
  {Γ A E : Set Plane} {dom : Domain (interior A) Γ} {c : Arcs (interior A) Γ}
  {p : Densities c} {I : Law p} {L δ gain lo hi τ r B K O : ℝ} {f : Frame L}
  {tube : Tube f A E δ} {v₀ : Setup f c p I.φ}
  {J₀ : Set ℝ} {J : Inlet.Band p r} {Z : Inlet.Fibre p r → Prop}
  {ψ w α β : ℝ → ℝ} {prep : Calibration.Preparation w}
  {n : ℕ} {σ : Fin n → Pulse.Slot}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {g g₀ : Signals c T} {l : VelocityInterpolation (interior A) P}
  {z : Scalar (interior A)} {u : Lp ℝ 2 (time T)}
  {op : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}

def sampleBudget (dom : Domain (interior A) Γ) (v₀ : Setup f c p I.φ) (limit slope C T X₀ : ℝ) :=
  Mesh.allowance dom v₀.smooth v₀.Y₀ limit slope C T X₀

theorem scaled_ident (hu : ⇑u =ᵐ[time T] α)
    (hg : ∀ᵐ t ∂time T, g₀ t = α t • v₀.q) : g₀ = scaled v₀.q u := by
  apply Lp.ext
  filter_upwards [hu,hg,scaled_eq v₀.q u] with t ht hg' hs
  rw [hs,ht,hg']


end

section
open SingleControl.CollarWave SingleControl.Signed
open SingleControl.Clock
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open scoped ContDiff

open Planar.ArcControl SingleControl.JointWall SingleControl.Signed
open SingleControl.Cone.Passive
open SingleControl.Pulse.Cartesian.LocalPath (sampleFactor)
open SingleControl.Calibration (scaled scaled_eq Measured Channel Attempt)
variable {T a b s θ h ρ d κ R M C H₀ C₁ R₁ R₂ N P X₀ slope limit Δ η ε err : ℝ}
  {Γ A E : Set Plane} {dom : Domain (interior A) Γ} {c : Arcs (interior A) Γ}
  {p : Densities c} {I : Law p} {L δ gain lo hi τ r B K O : ℝ} {f : Frame L}
  {tube : Tube f A E δ} {v₀ : Setup f c p I.φ}
  {J₀ : Set ℝ} {J : Inlet.Band p r} {Z : Inlet.Fibre p r → Prop}
  {ψ w α β : ℝ → ℝ} {prep : Calibration.Preparation w}
  {n : ℕ} {σ : Fin n → Pulse.Slot}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {g g₀ : Signals c T} {l : VelocityInterpolation (interior A) P}
  {z : Scalar (interior A)} {u : Lp ℝ 2 (time T)}
  {op : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}

variable (src : TiledSource tube dom v₀ prep J J₀ Z τ θ (gain*h) M gain lo hi B K O ψ)
variable (m : Timing T a b h ρ σ)
include m

theorem Timing.measured
    (hp : PacketPassage dom c p I v₀.Y₀ f E δ B θ (gain*h) h C Δ Q)
    (hr : ρ = θ^6*(gain*h)) (ha : ∀ i, |Clock.weights σ β i| ≤ O)
    (hC : 0 ≤ C) (hc : C*h ≤ 1) (hw : ρ ≤ C*h) (hb : ρ*mass w ≤ C*h)
    (hv : Velocity T C (fun t => level T a ρ d σ α t • v₀.Y₀))
    (hy : ∀ᵐ x ∂volume.restrict (interior A), ‖v₀.Y₀ x‖ ≤ C)
    (he : ∀ᵐ t ∂time T, g t = g₀ t + extra w σ (Clock.weights σ β) t • src.setup.q)
    (hf : ContDiff ℝ ∞ α) (hl : 0 ≤ limit)
    (hlim : ∀ t ∈ Icc 0 T, |level T a ρ d σ α t| ≤ limit)
    (hvar : ∀ i, (∫ t in strip h σ i, |deriv (level T a ρ d σ α) t|) ≤ X₀)
    (hx : 1 ≤ X₀)
    (hg : ∀ᵐ t ∂time T, g₀ t = level T a ρ d σ α t • v₀.q)
    (hs : SmoothLift (v₀.value dom) (v₀.diff dom) slope)
    (ht : Mesh.ReadsKicked dom v₀.Y₀ x j (program T a ρ d σ w α) g (ends σ) Q z)
    (hf' : (∫ t in Icc 0 T, ‖j t‖^2) ≤ X₀)
    (hfit : Mesh.Fine dom (1/4) (sampleBudget dom v₀ limit slope C T X₀) C h)
    (ch : Channel v₀.Y₀ (level T a ρ d σ α) u op H₀)
    (hbs : b ≤ s) (hoff : ∀ t, s ≤ t → α t = 0)
    (hAb : a ≤ b) (hi : ‖x.val‖ ≤ N)
    (hF : ‖Cone.Rough.wallLoad dom 1 j (scaled v₀.q u)‖ ≤ N)
    (hest : Estimates dom l T (1/4) (sampleFactor (1/4) (sampleBudget dom v₀ limit slope C T X₀))
      C C₁ H₀ N R₁ R₂ h) :
    Nonempty (Measured dom l s (1/4) (sampleFactor (1/4) (sampleBudget dom v₀ limit slope C T X₀))
      C C₁ H₀ R₁ R₂ h (-(θ^6*gain)*mass w) σ x j v₀.q v₀.Y₀ u
      (level T a ρ d σ α) β op Q (Q src.unit) z) := by
  have hr' : ∀ i, (σ i).r = θ^6*(gain*h) := fun i => (m.radius i).trans hr
  have mat := src.material (α := program T a ρ d σ w α) hp hr' ha hC m.packed m.history hc
    (hr ▸ hw) (fun i => (m.cost i).trans_le (mul_nonneg hC m.step.le)) (hr ▸ hb)
    hv hy (fun _ => rfl) he
  have reg := src.regular mat hr' (fun i => m.start.trans (m.gap i)) m.mono
    (level_smooth hf) hl hlim hvar hx hg hs
  have hop := (src.train hp hr' ha).1
  obtain ⟨J',hm,hp'⟩ := ch.physical
  have hres := Mesh.Regular.read hop reg ht v₀.lift l m.time_pos m.inside hm hp' hf'
    (by linarith) hfit
  rw [scaled_ident ch.value hg] at hres
  refine hres.elim fun q hq => ?_
  have hin : ‖q.U 0‖ ≤ N := (congrArg norm hq.1.start).trans_le hi
  refine Calibration.measure_cut hq.1 hq.2 ch (m.start.le.trans (hAb.trans hbs)) ?_
    (fun t h => level_off m.start (hAb.trans hbs) h (hoff t h))
    (src.incoming σ (Clock.weights σ β) Q)
    (m.drift_mass prep (by rw [hr,mul_assoc])) hest.small hest.le (hest.control q)
    (hest.energy q ch.bound hin hF)
  intro i
  exact (le_add_of_nonneg_right (half_pos m.step).le).trans ((m.span i).2.trans hbs)

end

end SingleControl.SignedRealization
