module
public import Boundary.Spatial
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Finite pole sets do not disconnect an open planar domain -/

@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Metric LocalizedBoundary.Spatial

private theorem punctured_ball {x : Plane} {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball x r \ {x}) := by
  have hd : 1 < Module.rank ℝ Plane := by
    rw [rank_prod',Module.rank_self]
    norm_num
  let f := OpenPartialHomeomorph.univBall x r
  have hs : f.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have ht : f.target = ball x r := OpenPartialHomeomorph.univBall_target x hr
  have h₀ : f 0 = x := OpenPartialHomeomorph.univBall_apply_zero x r
  have hi : Function.Injective f := injOn_univ.mp (hs ▸ f.injOn)
  have he : f '' ({0}ᶜ : Set Plane) = ball x r \ {x} := by
    rw [show ({0}ᶜ : Set Plane) = univ \ {0} by ext; simp]
    rw [image_sdiff hi, image_singleton, h₀,← hs,f.image_source_eq_target,ht]
  rw [← he]
  exact (isConnected_compl_singleton_of_one_lt_rank hd 0).isPreconnected.image f
    (OpenPartialHomeomorph.continuous_univBall x r).continuousOn

private theorem remove_one {D : Set Plane} (ho : IsOpen D) (hc : IsPreconnected D)
    (x : Plane) : IsPreconnected (D \ {x}) := by
  by_cases hx : x ∈ D
  · obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho x hx
    have aux {U V : Set Plane} (hu : IsOpen U) (hv : IsOpen V)
        (h : D \ {x} ⊆ U ∪ V) (h₁ : ((D \ {x}) ∩ U).Nonempty)
        (h₂ : ((D \ {x}) ∩ V).Nonempty)
        (hn : ¬ ((ball x r \ {x}) ∩ V).Nonempty) :
        ((D \ {x}) ∩ (U ∩ V)).Nonempty := by
      have hcov : D ⊆ (U ∪ ball x r) ∪ (V \ {x}) := by
        intro y hy
        by_cases he : y = x
        · exact .inl (.inr (he.symm ▸ mem_ball_self hr))
        exact (h ⟨hy,he⟩).imp Or.inl (fun h => ⟨h,he⟩)
      obtain ⟨u,⟨hud,_⟩,hu'⟩ := h₁
      obtain ⟨v,⟨hvd,hne⟩,hv'⟩ := h₂
      obtain ⟨y,hy,hy',hv'',hne'⟩ := hc _ _ (hu.union isOpen_ball) (hv.sdiff isClosed_singleton)
        hcov ⟨u,hud,.inl hu'⟩ ⟨v,hvd,hv',hne⟩
      exact ⟨y,⟨hy,hne'⟩,hy'.elim id (fun hb => (hn ⟨y,⟨hb,hne'⟩,hv''⟩).elim),hv''⟩
    intro U V hu hv h h₁ h₂
    by_cases hv' : ((ball x r \ {x}) ∩ V).Nonempty
    · by_cases hu' : ((ball x r \ {x}) ∩ U).Nonempty
      · have hsub : ball x r \ {x} ⊆ D \ {x} := sdiff_subset_sdiff_left hs
        obtain ⟨y,hy,h'⟩ := punctured_ball hr U V hu hv (hsub.trans h) hu' hv'
        exact ⟨y,hsub hy,h'⟩
      rw [inter_comm U V]
      exact aux hv hu (by rwa [union_comm]) h₂ h₁ hu'
    exact aux hu hv h h₁ h₂ hv'
  rwa [sdiff_singleton_eq_self hx]

theorem punctured {D K : Set Plane} (ho : IsOpen D) (hc : IsPreconnected D) (hk : K.Finite) :
    IsPreconnected (D \ K) := by
  induction K, hk using Set.Finite.induction_on with
  | empty => simpa using hc
  | @insert x K hx hk ih =>
    rw [← singleton_union,union_comm,← sdiff_sdiff]
    exact remove_one (ho.sdiff hk.isClosed) ih x

end SingleControl.Fold
