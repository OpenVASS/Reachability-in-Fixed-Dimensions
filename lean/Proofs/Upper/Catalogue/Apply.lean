import Proofs.Upper.Catalogue.Cube

namespace VASS.Ordinary.Journey
open Linear Linear.Ordered Linear.Grouping Linear.Ordered.Family

variable {d L V A U E N q s c D : ℕ} {W : Fin s → Journey d}
    {r : Fin s → Representatives d} {P : Interval d s c} {f : Fin s → Row d}

theorem store_budget {m : ℕ} (h : m ≤ L) :
    visitBox d N V E q m ≤ N + visitBox d N V E q L :=
  (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ h)) _).trans
    (Nat.le_add_left _ _)

theorem Layout.group (h : Layout W P.space r A U L V)
    {b : Fin s → Stock d} (ho : ∀ k, (W k).Old (P.column k) (P.stock k) (b k) D L V E)
    (hp : Report P f N q)
    (hs : ∀ k, (W k).Stored P.space (f k) (visitBox d N V E q (W k).graph.length)) :
    Grouped W P.space r f A U (N + visitBox d N V E q L) L V := by
  obtain ⟨C,hc,hm⟩ := catalogue_cube d (L*V)
  have hb k := bounded_effects (ho k).length (ho k).updates
  have hcat := report_catalogue hp h.positive
    (fun k => (h.levels k).effects) (fun k => hm _ (hb k))
  have hr : Route W P.space r f C A U (N + visitBox d N V E q L) := by
    refine ⟨h.small,h.positive,hp.active,hcat.order,?_,hcat.listed,?_⟩
    · intro k
      exact ⟨(ho k).run,h.levels k,h.entry k,
        fun i => (hp.bound k i).trans (Nat.le_add_right _ _),(hs k).sign,
        fun u v y e g => ((hs k).box u v y e g).trans (store_budget (ho k).length)⟩
    · intro k v hv
      obtain ⟨a,ha,rfl⟩ := hb k v hv
      exact ⟨a,fun i => (ha i).trans h.size,rfl⟩
  obtain ⟨S,hg,hi,hl⟩ := grouping_lemma _ _ _ _ _ _ _ _ hr
  exact ⟨C,S,hc,hr,hg,hi,hl⟩

end VASS.Ordinary.Journey
