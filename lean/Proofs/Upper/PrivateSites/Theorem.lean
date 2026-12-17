import Proofs.Upper.PrivateSites.Move

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}

open Private

theorem private_sites : PrivateSites := by
  obtain ⟨c,hc⟩ := private_peaks
  refine ⟨c,?_⟩
  intro d G H A L s B r T n hd hl hv hg hw hs hr _ hp X
  choose z hz using fun k => CutStock.state hw k
  have ht (k) : Run G (z k) (A.word.drop k) A.finish := by
    have he : Run G A.start (A.word.take k ++ A.word.drop k) A.finish := by simpa
    exact he.cut_unique (hz k)
  have hu (k) (hk : k ≤ n) : WithReturns G A.waiting A.start.pc (marking A.start)
      (A.word.take k) (guardAt G A T k) X := by
    have h : A.word.take k <+: A.word.take n := by
      simpa only [List.take_take,min_eq_left hk] using List.take_prefix k (A.word.take n)
    exact hc G H A.waiting _ _ _ _ L s B r T hd hl hv hg (hz k).walk
      (actual (hz k) (fun _ _ => rfl)) (fun i hi => Int.ofNat_le.mpr (hs i hi)) hr
      (hp.trans (Nat.add_le_add_left (rankOn_mono _ (Unraised.along h)) _))
  have hb (k) (hk : k ≤ n) : ∀ i ∈ guardAt G A T k, (z k).stock i ≤ X := by
    intro i hi
    apply Int.ofNat_le.mp
    rw [(hz k).effect_eq]
    exact (hu k hk).1.exit i hi
  refine ⟨fun k => tag hl X (guardAt G A T k) (z k),?_⟩
  intro a b ha hbn e m hm
  obtain ⟨_,he⟩ := decode hl (ht a) (ht b) e (hb a (ha.trans hbn)) (hb b hbn)
  apply stop hl hv (hz b)
  apply Conic.trans hm
  rintro _ ⟨k,hak,hkb,ho⟩
  exact offer hl hv (hz a) (hz b) Unraised.inside (hu b hbn) he hak hkb ho

end VASS.Ordinary.Raw.Terminal
