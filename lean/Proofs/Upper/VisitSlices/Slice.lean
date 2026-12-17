import Proofs.Upper.VisitSlices.Range

/-! The clipped word is an infix of the old letter word. A slice starting
at the very first cut is a prefix, which allows the induction to keep all
intervening letters, even those carrying no movement. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping

variable {d P a b c i j k T L : ℕ} {G u v w : List (Arc d)} {C : Chunk d}
  {J : Journey d} {x y : Config d} {D E : Visit d P} {cs ds es : List (Visit d P)}
  {m : List (Stock d)} {W : Finset (Fin d)}

theorem PoolsAt.split_letters (hp : PoolsAt G C cs) (hv : Visits G C a b cs)
    (ha : a ≤ i) (hi : i ≤ j) (hb : j < b) (hm : OfferedList G C i j m) :
    ∃ ds : List (Visit d P), Visits G C i (j+1) ds ∧ PoolsAt G C ds ∧
      ds.flatMap Visit.moves = m ∧ ∃ u v,
      u ++ ds.map Visit.letter ++ v = cs.map Visit.letter ∧ (i = a → u = []) := by
  induction hv generalizing i m with
  | nil => omega
  | @cons D b cs hD ht ih =>
    by_cases h₁ : i ≤ D.last
    · have hd := hp D List.mem_cons_self
      by_cases h₂ : j ≤ D.last
      · obtain ⟨h₃,h₄⟩ := hd.crop hD ha hi h₂ hm
        exact ⟨[⟨_,_,D.letter,m⟩],.cons h₃ (.nil _),.cons h₄ .nil,
          by simp,[],cs.map Visit.letter,rfl,fun _ => rfl⟩
      obtain ⟨l,r,rfl,hl,hr⟩ := hm.divide h₁ (Nat.lt_of_not_ge h₂)
      obtain ⟨h₃,h₄⟩ := hd.crop hD ha h₁ le_rfl hl
      obtain ⟨ds,hd,hp',he,u,v,hf,hu⟩ := ih hp.drop le_rfl (by omega) hb hr
      obtain rfl := hu rfl
      simp only [List.nil_append] at hf
      refine ⟨⟨i,D.last,D.letter,l⟩::ds,.cons h₃ hd,.cons h₄ hp',?_,[],v,?_,fun _ => rfl⟩
      · simp only [List.flatMap_cons,he]
      simp only [List.nil_append,List.map_cons,List.cons_append,hf]
    obtain ⟨ds,hd,hp',he,u,v,hf,_⟩ := ih hp.drop (by omega) hi hb hm
    refine ⟨ds,hd,hp',he,D.letter::u,v,?_,?_⟩
    · simp only [List.map_cons,List.cons_append,hf]
    have := hD.order
    omega

theorem PoolsAt.slice (hp : PoolsAt G C cs) (hv : Visits G C a b cs)
    (ha : a ≤ i) (hi : i ≤ j) (hb : j < b) (hm : OfferedList G C i j m) :
    ∃ ds : List (Visit d P), Visits G C i (j+1) ds ∧ PoolsAt G C ds ∧
      ds.flatMap Visit.moves = m ∧ ds.map Visit.letter <:+: cs.map Visit.letter := by
  obtain ⟨ds,hd,hp',he,u,v,hf,_⟩ := hp.split_letters hv ha hi hb hm
  exact ⟨ds,hd,hp',he,u,v,hf⟩

end VASS.Ordinary.Raw.Terminal.Outer
