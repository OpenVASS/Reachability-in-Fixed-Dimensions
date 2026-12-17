import Proofs.Upper.TimedSites.Choose

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping Linear.Selection

variable {d n k L V h s U B E : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J D W : Finset (Fin d)} {H : Space d} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {m : Fin n → Stock d}

theorem Dated.run (ht : Dated G W L x w y t) : Run G x w y := by
  induction ht with
  | nil => exact .nil _
  | edge ha hf _ ih => exact .cons ha hf ih
  | stop _ _ _ _ _ _ ih => exact ih

theorem Dated.sites (ht : Dated G W L x w y t) : ∀ Y ∈ t, Y.Ready L := by
  induction ht with
  | nil => simp
  | edge _ _ _ ih => exact ih
  | stop hr _ _ _ _ _ ih =>
    intro Y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hr
    exact ih _ hy

namespace Timed

variable {g : Fin A.word.length → Stock d} {b : Fin A.word.length → ℝ}

theorem realize (hw : Run G A.start A.word A.finish) (hl : G.length ≤ L)
    (hv : BoundUpdates G L) (ht : StackStock G H A g E)
    (hs : ShortStock D (fun i => (A.start.stock i : ℝ) + E) g b B) :
    ∃ t, Timed G D A L E B t := by
  obtain ⟨Y,hy,he⟩ := choose hl hv ht hs.nonnegative
  obtain ⟨T,hc,hb⟩ := hs.count
  have hg := bills he hb
  refine ⟨_,positions hw hy T,(length Y T).le.trans hc,?_,?_⟩
  · intro i hi u v hp
    obtain ⟨n,hn⟩ := boundary (few Y T) hg hp
    rw [hn]
    have h : 0 ≤ (A.start.stock i : ℝ) + E + beforeSum (rescale g b) n i := hs.paid i hi n
    linarith
  · intro i
    rw [total,Finset.sum_congr rfl (fun k _ => hg k),hs.total]
    exact ht.total i

end Timed

theorem timed_sites : TimedSites := by
  obtain ⟨b,hb⟩ := fresh_stock
  refine ⟨b,?_⟩
  intro d G H A D L s h U hd hl hv hg ha hs
  obtain ⟨m,hm⟩ := hb _ _ _ _ _ _ _ hd hl hv hg ha
  have hp := hm.paid D (fun i => A.start.stock i) (fun _ _ => le_rfl)
  obtain ⟨a,he⟩ := (stock_compression _ _ _ m hm.silent hp).2 hs
  exact Timed.realize ha.run hl hv hm he

end VASS.Ordinary.Raw.Terminal
