import Proofs.Upper.StoredPeaks.Portions
import Proofs.Upper.StoredChunk.Theorem
import Proofs.Upper.RoomPayment.Chunk

/-! Transport a paid movement list from the active rows of an exact
product. The target can test any subset of the original stock tests.
The two errors bound the prefix debits and the total displacement. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {I : Finset (Fin d)} {i : Fin d} {M' a b T P : ℕ}
  {Y : Site d} {t : List (Site d)} {β : Stock d} {m₀ : List (Stock d)}
variable {C : Chunk d} {Q : List (Arc d)}
variable {E : ℕ}

open Outer

theorem StoredChunk.pay_part (hs : StoredChunk G K f D A C) (hw : W ⊆ C.waiting)
    (hi : InactiveRows K C.start (C.waiting \ W)) (ha : A.Good G s h U) (ht : T ≤ h)
    (hp : Payment K I (C.keep W) B M T m₀)
    (hj : J \ A.waiting ⊆ I \ A.waiting)
    (hf : ∀ i, |(C.start.stock i : ℝ) + m₀.sum i - C.finish.stock i| ≤ E) (hb : B ≤ N)
    (he : E ≤ N) : Scales.Part G J A N M T := by
  obtain ⟨l,hl,hn,ho,hd⟩ := Payment.forget hs (hp.guardRows hw hi)
  refine ⟨l,shared_peaks _ _ _ _ _ _ _ _ ha ht hl,hn,?_,?_⟩
  · intro i hi u v huv
    change l = u ++ v at huv
    have hsub : u.map Site.move <+: l.map Site.move := ⟨v.map Site.move,by rw [huv,List.map_append]⟩
    have h := hd _ hsub i (hj hi)
    change 0 ≤ (A.start.stock i : ℝ) + B + billSum u i at h
    have hb' : (B:ℝ) ≤ N := by exact_mod_cast hb
    linarith
  intro i
  change |(A.start.stock i : ℝ) + (l.map Site.move).sum i - A.finish.stock i| ≤ N
  rw [ho,← hs.forget]
  exact (hf i).trans (by exact_mod_cast he)

theorem StoredChunk.peaks_part (hs : StoredChunk G K f D A C) (hw : W ⊆ C.waiting)
    (hi : InactiveRows K C.start (C.waiting \ W)) (ha : A.Good G s h U) (ht : T ≤ h)
    (hp : AtPeaks K (C.keep W) M T 0 C.word.length t) (hn : t.length ≤ M)
    (hd : ∀ i, ∀ u v, t = u ++ v → -(E:ℝ) ≤ (C.start.stock i : ℝ) + billSum u i)
    (hf : ∀ i, |(C.start.stock i : ℝ) + billSum t i - C.finish.stock i| ≤ E) :
    Scales.Part G J A E M T := by
  refine hs.pay_part hw hi ha ht (I := J) (B := E) (m₀ := t.map Site.move)
    ⟨t,hp,hn,rfl,?_⟩ (Finset.Subset.refl _) hf le_rfl le_rfl
  intro u hu i _
  obtain ⟨u,⟨v,hv⟩,rfl⟩ := List.prefix_map_iff.mp hu
  change 0 ≤ (C.start.stock i : ℝ) + E + billSum u i
  linarith [hd i u v hv.symm]

theorem StoredChunk.selected_part (hs : StoredChunk G K f D A C) (hw : W ⊆ C.waiting)
    (hi : InactiveRows K C.start (C.waiting \ W)) (ha : A.Good G s h U)
    (hp : Selected K Finset.univ (C.keep W) M E t) :
    Scales.Part G J A E M h :=
  hs.peaks_part hw hi ha le_rfl (hp.access.peaks h) hp.count
    (fun i => hp.paid _ (Finset.mem_univ i)) hp.finish

theorem StoredChunk.cross_part (hs : StoredChunk G K f D A C) (hw : W ⊆ C.waiting)
    (hi : InactiveRows K C.start (C.waiting \ W)) (ha : A.Good G s h U)
    (hr : Run K C.start C.word C.finish)
    (hp : AtPeaks K (C.keep W) M h 0 C.word.length t) (hn : t.length ≤ M)
    (hm : Matched C.word E t) :
    Scales.Part G J A E M h :=
  hs.peaks_part hw hi ha le_rfl hp hn (hm.pay hr).1 (hm.pay hr).2

end VASS.Ordinary.Raw.Terminal
