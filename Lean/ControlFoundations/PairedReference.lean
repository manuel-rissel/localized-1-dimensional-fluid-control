module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PairedFree

/-!
# Uniform replacement with a rough prescribed force

A finite set of smooth comparison solutions controls all members of a
compact parameter family. The actual solutions are measured only at
order m. The smooth references may be discontinuous in the parameter.
Only the forces must vary continuously. Neither higher derivatives of
the actual family nor the rate of convergence
of any regularization enter the mesh choice.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.PairedReference

open Set Filter Families PairedMesh
open FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalForcedReference DerivativeEnergyNorm
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {X : Type*} [PseudoMetricSpace X] {K : Type*} {m : ℕ}
    {ν T M C L H s η u R ε : ℝ} {D : SmoothFreeEvolution.Data ν}
    {Q : ℝ → ℝ} {e : Evolution X} {eval : X → K → Sobolev (m:ℝ)}
    {v : K → Reference ν T}

private theorem one_error {Δ r q b x y z : ℝ} (hC : 0 ≤ C) (hΔ : 0 < Δ)
    (hL : 0 ≤ L) (hη : 0 < η)
    (hb : b < 1/2)
    (hcost : Real.exp (C*Δ) * (r + (q + 3*η*Δ)) + (3*L)*Δ^2 < b)
    (hx : x^2 < r) (hf : Real.exp (C*Δ) * (x^2 + q) < 1/2 →
      y^2 ≤ Real.exp (C*Δ) * (x^2 + q))
    (hz : 0 ≤ z) (hdef : z ≤ y + (L*Δ^2 + Δ*η)) :
    z^2 < b := by
  have hd : 0 ≤ L*Δ^2 + Δ*η := by positivity
  have h₁ := Real.one_le_exp_iff.mpr (mul_nonneg hC hΔ.le)
  have h₂ := mul_le_mul_of_nonneg_left hx.le (Real.exp_pos (C*Δ)).le
  have h₃ := le_mul_of_one_le_left (show 0 ≤ 3*η*Δ by positivity) h₁
  have h₄ : Real.exp (C*Δ) * (x^2 + q) + 3*(L*Δ^2 + Δ*η) < b := by
    linarith only [hcost,h₂,h₃]
  have h₅ : Real.exp (C*Δ) * (x^2 + q) < 1/2 := by linarith
  have h₆ := hf h₅
  exact (error_sq hz hdef h₆ (by linarith) hd (by nlinarith only [h₄,hb,h₆,sq_nonneg y])).trans_lt h₄

def projected (m : ℕ) (v : Reference ν T) (t : ℝ) :=
  projection (m:ℝ) (realize m (field v.force t))

/-- The neighborhoods compare projected forces at every time. Each
point is compared with the same center throughout the entire mesh. -/
structure Cover (eval : X → K → Sobolev (m:ℝ)) (v : K → Reference ν T)
    (x target : X) (u η ε : ℝ) [TopologicalSpace K] where
  centers : Finset K
  patch : K → Set K
  closed : ∀ p, IsClosed (patch p)
  covers : ∀ q, ∃ p ∈ centers, q ∈ patch p
  initial : ∀ p, ∀ q ∈ patch p, energyNorm m (eval x q - realize m ((v p).state 0))^2 < u
  force : ∀ p, ∀ q ∈ patch p, ∀ t ∈ Icc (0:ℝ) T,
    energyNorm m (projected m (v q) t - projected m (v p) t) ≤ η
  terminal : ∀ p, ∀ q ∈ patch p,
    dist (eval target q) (realize m ((v p).state T)) < ε

variable [TopologicalSpace K]

theorem exists_cover [CompactSpace K] [T2Space K]
    (hc : Continuous (fun z : X × K => eval z.1 z.2))
    (hf : Continuous (fun z : K × Icc (0:ℝ) T => realize m (field (v z.1).force z.2)))
    (target : X) (ht : ∀ p, dist (eval target p) (realize m ((v p).state T)) < ε)
    (x : X) (hx : ∀ p, energyNorm m (eval x p - realize m ((v p).state 0))^2 < u)
    (hη : 0 < η) : Nonempty (Cover eval v x target u η ε) := by
  classical
  let U := fun p => {q |
    energyNorm m (eval x q - realize m ((v p).state 0))^2 < u ∧
    (∀ t ∈ Icc (0:ℝ) T, energyNorm m (projected m (v q) t - projected m (v p) t) ≤ η) ∧
    dist (eval target q) (realize m ((v p).state T)) < ε}
  have hU : ∀ p, U p ∈ 𝓝 p := by
    intro p
    have hcx : Continuous (fun q => eval x q) := hc.comp (continuous_const.prodMk continuous_id)
    have h : Continuous (fun q => energyNorm m (eval x q - realize m ((v p).state 0))^2) :=
      ((energyNorm_continuous m).comp (hcx.sub continuous_const)).pow 2
    have ht' : Continuous (fun q => dist (eval target q) (realize m ((v p).state T))) :=
      (hc.comp (continuous_const.prodMk continuous_id)).dist continuous_const
    exact ((h.tendsto p).eventually (Iio_mem_nhds (hx p))).and
      ((FamilySplitting.near_force m v hf p hη).and ((ht'.tendsto p).eventually (Iio_mem_nhds (ht p))))
  choose A hA hclosed hsub using fun p => exists_mem_nhds_isClosed_subset (hU p)
  obtain ⟨S,_,hs⟩ := isCompact_univ.elim_nhds_subcover A (fun p _ => hA p)
  refine ⟨⟨S,A,hclosed,?_,fun p _ hq => (hsub p hq).1,fun p _ hq => (hsub p hq).2.1,
    fun p _ hq => (hsub p hq).2.2⟩⟩
  intro q
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hs (mem_univ q))
  obtain ⟨hp',hq⟩ := mem_iUnion.mp hp
  exact ⟨p,hp',hq⟩

variable {x target : X}

def Cover.tube (A : Cover eval v x target u η ε) (t r : ℝ) : Set X :=
  {y | ∀ p ∈ A.centers, ∀ q ∈ A.patch p,
    energyNorm m (eval y q - realize m ((v p).state t))^2 < r}

theorem Cover.isOpen_tube [CompactSpace K] (A : Cover eval v x target u η ε)
    (hc : Continuous (fun z : X × K => eval z.1 z.2)) (t r : ℝ) : IsOpen (A.tube t r) := by
  let F := fun p => {y : X | ∀ q : A.patch p,
    energyNorm m (eval y q - realize m ((v p).state t))^2 < r}
  have he : A.tube t r = ⋂ p ∈ A.centers, F p := by
    ext y
    simp only [Cover.tube,mem_ofPred_eq,mem_iInter,F,Subtype.forall]
  rw [he]
  apply isOpen_biInter_finset
  intro p _
  let : CompactSpace (A.patch p) := isCompact_iff_compactSpace.mp (A.closed p).isCompact
  have h : Continuous (fun z : X × A.patch p => eval z.1 z.2) :=
    hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  exact open_tube (((energyNorm_continuous m).comp
    (h.sub (continuous_const (y := realize m ((v p).state t))))).pow 2) r

omit [PseudoMetricSpace X] in
theorem Cover.mono (A : Cover eval v x target u η ε) (t : ℝ) : Monotone (A.tube t) :=
  fun _ _ hab _ hw p hp q hq => (hw p hp q hq).trans_le hab

omit [PseudoMetricSpace X] in
theorem Cover.end_close (A : Cover eval v x target u η ε)
    (hr : ∀ y p, TorusReal.IsReal (eval y p).val)
    {y : X} (hy : y ∈ A.tube T R) (p : K) :
    ‖eval y p - eval target p‖ < Real.sqrt R + ε := by
  obtain ⟨q,hq,hp⟩ := A.covers p
  have h := hy q hq p hp
  have he := (norm_le_energy m (eval y p) (hr y p) ((v q).state T)).trans_lt
    (Real.lt_sqrt_of_sq_lt h)
  rw [← dist_eq_norm] at he ⊢
  have hend := A.terminal q p hp
  rw [dist_comm] at hend
  exact (dist_triangle _ _ _).trans_lt (add_lt_add he hend)

set_option maxHeartbeats 550000 in
theorem Cover.step (A : Cover eval v x target u η ε) (hfree : FreeComparison e eval D Q M C)
    (hjump : Jumps e eval v) (hC : 0 ≤ C) (hL : 0 ≤ L) (hη : 0 < η)
    (hl : ∀ p ∈ A.centers, Local D m (v p) M L H)
    {t Δ r b : ℝ} (ha : 0 ≤ s+t) (hend : s+t+Δ ≤ e.terminalTime)
    (ht : t ∈ Icc (0:ℝ) T) (hter : t+Δ ≤ T) (hΔ : 0 < Δ) (hH : Δ ≤ H)
    (hb : b < 1/2)
    (hcost : Real.exp (C*Δ) * (r + ((Q (s+t+Δ) - Q (s+t)) + 3*η*Δ)) + (3*L)*Δ^2 < b)
    (w : X) (hw : w ∈ A.tube t r) :
    ∃ y z, Shortens e (s+t) (s+t+Δ) w y ∧ e.Relates y z ∧ z ∈ A.tube (t+Δ) b := by
  obtain ⟨y,hy,hcomp⟩ := hfree (s+t) Δ ha hΔ hend w
  obtain ⟨z,hz,hjump'⟩ := hjump t ht Δ hΔ y
  refine ⟨y,z,hy,hz,?_⟩
  intro p hp q hq
  let V := (v p).state t
  let W := realize m (D.curve V Δ)
  let U := realize m ((v p).state (t+Δ))
  have hhigh : ∀ τ ∈ Icc (0:ℝ) Δ, ‖realize (m+3) (D.curve V τ)‖ ≤ M+1 :=
    fun τ hτ => (hl p hp).high t ht τ ⟨hτ.1,hτ.2.trans hH⟩
  refine one_error hC hΔ hL hη hb hcost (hw p hp q hq)
    (hcomp q V ((v p).divergence t ht) hhigh) (energyNorm_nonneg _ _) ?_
  let a := eval y q - W
  let d := W + Δ • projected m (v p) t - U
  let f := Δ • (projected m (v q) t - projected m (v p) t)
  have he : eval z q - U = a + (d+f) := by
    rw [hjump']
    unfold a d f projected
    rw [smul_sub]
    abel
  have hd : energyNorm m d ≤ L*Δ^2 := (hl p hp).defect Δ hΔ hH t ht hter
  have hf : energyNorm m f ≤ Δ * η := by
    unfold f
    rw [energyNorm_smul,abs_of_pos hΔ]
    exact mul_le_mul_of_nonneg_left (A.force p q hq t ht) hΔ.le
  change energyNorm m (eval z q - U) ≤ _
  rw [he]
  exact (energyNorm_add_le _ _ _).trans
    (add_le_add le_rfl ((energyNorm_add_le _ _ _).trans (add_le_add hd hf)))

set_option maxHeartbeats 650000 in
theorem Cover.replace [CompactSpace K] (A : Cover eval v x target u η ε)
    (hfree : FreeComparison e eval D Q M C) (hjump : Jumps e eval v)
    (hc : Continuous (fun z : X × K => eval z.1 z.2))
    (hC : 0 ≤ C) (hQ : MonotoneOn Q (Icc (0:ℝ) e.terminalTime))
    (hs : 0 ≤ s) (hsT : s+T ≤ e.terminalTime) (hT : 0 < T)
    (hu : 0 < u) (hη : 0 < η) (hR : R ≤ 1/2)
    (hsmall : (u + (Q (s+T) - Q s + 3*η*T)) * Real.exp (C*T) < R)
    (hL : 0 ≤ L) (hH : 0 < H) (hl : ∀ p ∈ A.centers, Local D m (v p) M L H) :
    ∃ y z, Shortens e s (s+T) x y ∧ e.Relates y z ∧ z ∈ A.tube T R := by
  obtain ⟨n,hn,hmesh⟩ := sufficiently_fine (L := 3*L) hH hsmall
  have hΔH := (hmesh n le_rfl).1.le
  let Δ := T/(n:ℝ)
  let U := fun k : ℕ => A.tube ((k:ℝ)*Δ)
  let B := fun k : ℕ => Q (s + k*Δ) - Q s + 3*η*(k*Δ)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hΔ : 0 < Δ := div_pos hT hn'
  have hlen : (n:ℝ)*Δ = T := by unfold Δ; field_simp
  have hmem (i : ℕ) (hi : i ≤ n) : (i:ℝ)*Δ ∈ Icc (0:ℝ) T :=
    PhysicalSplitStates.mesh_time_mem hT.le hn hi
  have hmem' (i : ℕ) (hi : i ≤ n) : s+i*Δ ∈ Icc (0:ℝ) e.terminalTime :=
    ⟨add_nonneg hs (hmem i hi).1,(add_le_add le_rfl (hmem i hi).2).trans hsT⟩
  have hmono : ∀ i j, i ≤ j → j ≤ n → B i ≤ B j := by
    intro i j hij hj
    have hle := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ j by exact_mod_cast hij) hΔ.le
    exact add_le_add (sub_le_sub (hQ (hmem' i (hij.trans hj)) (hmem' j hj)
      (add_le_add le_rfl hle)) le_rfl) (mul_le_mul_of_nonneg_left hle (by positivity))
  have he : B n = Q (s+T) - Q s + 3*η*T := by unfold B; rw [hlen]
  have hbound : (u + B n + (3*L+1)*T^2/(n:ℝ)) * Real.exp (C*T) < R := by
    rw [he]
    exact (hmesh n le_rfl).2
  have hzero : x ∈ U 0 u := by
    simp only [U,Nat.cast_zero,zero_mul]
    exact fun p _ q hq => A.initial p q hq
  have htube : A.tube T R = U n R := by unfold U; rw [hlen]
  rw [htube]
  refine mesh e s T n U B hs hsT hT hn hC (by positivity) hu (by simp [B]) hmono
    (fun _ _ => A.isOpen_tube hc _) (fun _ _ => A.mono _) hbound ?_ x hzero
  intro k hk r b _ _ hb hcost w hw
  have ht : (k:ℝ)*Δ + Δ ≤ T := by
    simpa only [Nat.cast_succ,add_mul,one_mul] using (hmem (k+1) hk).2
  have hb' : s + k*Δ + Δ ≤ e.terminalTime := by
    rw [add_assoc]
    exact (add_le_add le_rfl ht).trans hsT
  have hd : B (k+1) - B k = Q (s+k*Δ+Δ) - Q (s+k*Δ) + 3*η*Δ := by
    unfold B
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc s]
    ring
  rw [hd] at hcost
  simp only [U,Nat.cast_succ,add_mul,one_mul]
  exact A.step hfree hjump hC hL hη hl (hmem' k hk.le).1 hb' (hmem k hk.le) ht
    hΔ hΔH (hb.trans_le hR) hcost w hw

set_option maxHeartbeats 650000 in
/-- Comparison with a smooth forced reference over the entire interval.
The initial state may be rough, as may the prescribed force charged in
Q. The mesh is selected only after the length T has been fixed. -/
theorem replacement [CompactSpace K] [T2Space K] (e : Evolution X)
    (eval : X → K → Sobolev (m:ℝ)) (D : SmoothFreeEvolution.Data ν)
    (Q : ℝ → ℝ) (C : ℝ) (hν : 0 < ν) (hm : 1 ≤ m)
    (hC : 0 ≤ C) (hQ : MonotoneOn Q (Icc (0:ℝ) e.terminalTime))
    (hr : ∀ y p, TorusReal.IsReal (eval y p).val)
    (hc : Continuous (fun z : X × K => eval z.1 z.2))
    (hfree : FreeComparison e eval D Q M C)
    (hs : 0 ≤ s) (hsT : s+T ≤ e.terminalTime) (hT : 0 < T)
    (v : K → Reference ν T)
    (hhigh : ∀ p, ∀ t ∈ Icc (0:ℝ) T, ‖realize (m+3) ((v p).state t)‖ ≤ M)
    (hf : Continuous (fun z : K × Icc (0:ℝ) T => realize m (field (v z.1).force z.2)))
    (target : X) (ht : ∀ p, dist (eval target p) (realize m ((v p).state T)) < ε - Real.sqrt R)
    (hjump : Jumps e eval v)
    (x : X) (hu : 0 < u)
    (hx : ∀ p, energyNorm m (eval x p - realize m ((v p).state 0))^2 < u)
    (hsmall : (u + (Q (s+T) - Q s)) * Real.exp (C*T) < R)
    (hR : R ≤ 1/2) :
    ∃ y, e.reaches s (s+T) x y ∧
      ∀ p, ‖eval y p - eval target p‖ < ε := by
  have hη : ∀ᶠ η : ℝ in 𝓝[>] 0,
      (u + (Q (s+T) - Q s + 3*η*T)) * Real.exp (C*T) < R := by
    have h : Continuous (fun η => (u + (Q (s+T) - Q s + 3*η*T)) * Real.exp (C*T)) := by
      fun_prop
    exact nhdsWithin_le_nhds ((h.tendsto 0).eventually (Iio_mem_nhds (by simpa using hsmall)))
  obtain ⟨η,hη',hsmall'⟩ := (eventually_mem_nhdsWithin.and hη).exists
  obtain ⟨A⟩ := exists_cover hc hf target ht x hx hη'
  obtain ⟨L,hL,H,hH,hl⟩ := local_finite D hν m hm v hhigh A.centers
  obtain ⟨w,z,hw,hj,hz⟩ :=
    A.replace hfree hjump hc hC hQ hs hsT hT hu hη' hR hsmall' hL hH hl
  obtain ⟨y,hy,hclose⟩ := implement hs hsT hw hj (A.isOpen_tube hc T R) hz
  exact ⟨y,hy,fun p => (A.end_close hr hclose p).trans_eq (add_sub_cancel _ _)⟩

end ControlFoundations.PairedReference
