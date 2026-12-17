import Proofs.Upper.Reported.Visits
import Proofs.Upper.Catalogue.Apply

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

noncomputable section

variable {d h l r c M N P R W S Q T D E : ℕ} {I : Panel d l r}

namespace Panel

variable {H : History d l} {m : Fin l → Fin r → ℕ} {f : Fin l → Row d}

theorem Original.reported (ho : I.Original H M E) (hd : 0 < I.period)
    (he : ∀ k, Erased (H.visit k).graph (H.visit k).word
      ((I.interval (fractions I.period m) H.z).gain k))
    (hr : Report (I.interval (fractions I.period m) H.z) f (Lineup.priceLimit M)
      (Lineup.reading d l M R (error M E))) :
    I.Reported H M R E m f := by
  rw [limit_eq] at hr
  let A := I.interval (fractions I.period m) H.z
  have hs (k) : (H.visit k).Stored I.stem.space (f k) (boxSize d l M R E (H.visit k).graph.length) :=
    Journey.Old.store (P := A) (k := k) (ho.actual k) hd (he k) (I.stem.member k) hr
  refine ⟨hr,he,fun k => ⟨hs k,restore (ho.actual k).run (ho.actual k).length
    (ho.actual k).updates (hs k)⟩,?_⟩
  intro g U B h
  exact Journey.Layout.group (P := A) (b := fun k => H.z k.succ) h ho.actual hr hs

end Panel

theorem report_rule : ReportRule := by
  obtain ⟨c,hc⟩ := Lineup.alternative
  refine ⟨c,?_⟩
  intro d h L M P R N W S Q T H E hn sc hw hp hl ho
  choose m hm using fun i => (ho i).counts (hl.high i).basis.pos
  rcases hc L M P R N W S Q T (fun i => Panel.fractions (L.panel i).period (m i))
      (fun i => (H i).z) (fun i => (Panel.error M (E i) : ℝ))
      hn sc hw hp hl (fun i => (ho i).shadow (hm i)) with hh|hh|⟨i,f,hr⟩
  · exact .inl hh
  · exact .inr (.inl hh)
  · exact .inr (.inr ⟨i,m i,f,(ho i).reported (hl.high i).basis.pos (hm i) hr⟩)

end
end VASS.Ordinary.Raw.Terminal
