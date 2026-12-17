import Proofs.Upper.FreeSelection.Induction

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {J : Journey d} {P : ℕ} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}
variable {n j : ℕ} {m₀ m₁ m₂ m₃ : List (Stock d)} {α₀ v₀ v₁ : Stock d}

variable {C D' : Visit d L} {cs ds us vs : List (Visit d L)}
    {js : List (Journey d)} {bs : List (Arc d)}
variable {R μ : ℕ → ℕ} {Ω Ω' : Finset (Letter d L)}

theorem free_selection : FreeSelection := by
  obtain ⟨c,hc,ht⟩ := VisitTest.create
  refine ⟨c+1,?_⟩
  intro d G H A L P s r R p q z m hd hp hl hv hj hg hw hs ha hk hr hm hb ho
  have h := ht G H A L P s r hd hp hl hv hg hw hs ha hk hr
  obtain ⟨cs,hcs,hn,rfl⟩ := visit_word _ _ _ hw hv hj m ho
  have hΩ : Greedy.Uses Visit.letter Finset.univ cs := fun _ _ => Finset.mem_univ _
  have hb' : p + Scan.width d ((Finset.univ : Finset (Letter d P)).card + z) ≤ q := by
    simpa only [Finset.card_univ] using hb
  obtain ⟨x,y,hw',h'⟩ := Free.select h hcs hm hΩ (n := z) hb'
  obtain ⟨t,ht',hl',he⟩ := h' 0 le_rfl (Nat.zero_le _)
  exact ⟨x,y,hw',t,ht'.relax (selectionCost.mono (Nat.le_succ _) le_rfl le_rfl le_rfl) le_rfl,
    hl'.trans (selectionCost.product hr (by omega)),he,fun _ _ h => (h.replace he).paid⟩

end VASS.Ordinary.Raw.Terminal
