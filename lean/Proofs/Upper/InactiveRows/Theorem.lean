import Proofs.Upper.InactiveRows.Sites
import Proofs.Upper.ActualLedger.Free
import Proofs.Upper.ExactStores.Kernel

/-! The ordinary visit test applies to the active rows. The projection
rank, silent space, and physical trajectory are unchanged. A paid
choice can be lifted to the original waiting set without changing any
movement or the bound on the number of sites. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {I : Finset (Fin d)} {i : Fin d} {M' a b T P : ℕ}
  {Y : Site d} {t : List (Site d)} {β : Stock d} {m₀ : List (Stock d)}

theorem silent_working (H : Space d) (W : Finset (Fin d)) :
    silentSpace H (working H W) = silentSpace H W := by
  apply le_antisymm
  · intro v hv
    refine ⟨hv.1,?_⟩
    intro i hi
    exact of_not_not fun h => h (hv.2 i (mem_working.mpr ⟨hi,v,hv.1,h⟩))
  exact fun _ hv => ⟨hv.1,fun _ hi => hv.2 _ (working_sub H W hi)⟩

theorem rank_working (H : Space d) (W : Finset (Fin d)) :
    rankOn H (working H W) = rankOn H W := by
  have h := rank_sum H (working H W)
  rw [silent_working] at h
  have := rank_sum H W
  omega

theorem inactive_selection : InactiveSelection := by
  obtain ⟨c,hc⟩ := local_visit_test
  refine ⟨c,?_⟩
  intro d G H A L P s r hd hp hl hv hg hw hu hs hr hR W
  have hsub : W ⊆ A.waiting := working_sub ..
  have hi : InactiveRows G A.start (A.waiting \ W) := inactive_rows hg hw hu
  refine ⟨?_,fun _ _ _ h => h.keep hsub,fun _ _ _ _ _ ht => hi.peaks hsub ht⟩
  apply hc G (A.keep W) L P s r hd hp hl hv hw (fun _ h => hs _ (hsub h)) hr
  intro i h
  change i ∈ W at h
  apply LocalProjection.of_global hg (Finset.singleton_subset_iff.mpr h)
  change rankOn H (working H A.waiting) ≤ r + rankOn H {i}
  rw [rank_working]
  have := (working_responsive H A.waiting).rank h (Finset.mem_singleton_self i)
  omega

theorem ExactMap.working_rank (hf : ExactMap G K f D) (hg : cycleSpace G ≤ H) (hd : D ⊆ W) :
    rankOn (cycleSpace K) (working (silentSpace H D) W) + rankOn H D ≤ rankOn H W :=
  (Nat.add_le_add_right (rankOn_mono _ (working_sub ..)) _).trans (hf.rank hg hd)

namespace Outer

theorem ActualLedger.keep (ha : ActualLedger G H A B m₀) (hd : D ⊆ A.waiting) :
    ActualLedger G H (A.keep D) B m₀ :=
  ⟨ha.source.keep hd,ha.integral,
    fun v hv => ⟨(ha.silent v hv).1,fun i hi => (ha.silent v hv).2 i (hd hi)⟩,
    ha.track,ha.finish,ha.paid⟩

theorem Payment.guardRows (hp : Payment G J (A.keep D) B M T m₀)
    (hd : D ⊆ A.waiting) (hf : InactiveRows G A.start (A.waiting \ D)) :
    Payment G J A B M T m₀ := by
  obtain ⟨t,ht,hl,he,hpaid⟩ := hp
  refine ⟨_,hf.peaks hd ht,by simpa using hl,?_,?_⟩
  · rwa [Site.guardRows_moves]
  rw [Site.guardRows_moves]
  apply hpaid.sub
  intro i hi
  obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hi
  exact Finset.mem_sdiff.mpr ⟨hj,fun h => hn (hd h)⟩

end Outer
end VASS.Ordinary.Raw.Terminal
