import Proofs.Upper.VisitReadings.Plain
import Proofs.Upper.VisitReadings.Support

/-! A mark trial supplies all four low faces and actual repeated sections, without imposing further tests on their starting visits. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P a b n k e p q : ℕ} {G : List (Arc d)} {C : Chunk d}
    {T S J : Finset (Fin d)} {K : Space d} {s : ℕ → ℝ} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List (View d P)} {V : View d P}
    {β : ℝ} {Ω : Finset (Letter d P)}

theorem ReadingRules.trial {Y : Stock d → List (Visit d P) → Prop}
    (rule : ReadingRules G C K T β s Y μ R p q k e)
    (hm : Monotone s) {gs hs : List (List (View d P))}
    {B : Finset (Profile d (Letter d P))}
    (hg : Marked (View.faces K T β) S (gs++(V::t)::hs))
    (hu : Uses (profile View.char View.read s) B (gs++(V::t)::hs))
    (hb : Greedy.Blocks (profile View.char View.read s) B (k+2+1) ((V::t)::hs))
    {j : ℕ} (hi : p ≤ j) (hj : j ≤ q) (ht : AllRaised G C (R j) V.item.last) :
    Interval G C T View.item (RecordData Y) μ R p j e (gs.flatten ++ V::(t++hs.flatten)) := by
  intro a b x hv hy hp
  obtain ⟨hr,hy⟩ := hy
  have hr' : Recorded x (gs++(V::t)::hs).flatten := by
    simpa only [List.flatten_append,List.flatten_cons,List.cons_append] using hr
  have hlow := hr'.begins (begins_group hg (by simp))
  obtain ⟨ds,es,vs,Ω,h,J,he,h₀,h₁,h₂,h₃,huse,hds,hes,hvs,hband⟩ :=
    marked_bands (View.faces K T β) S View.char View.read s S k gs ((V::t)::hs) B
      hm (face_size hlow) hg hu hb
  obtain ⟨W,l,rfl,hW⟩ := h₁
  rw [List.flatten_cons,List.cons_append,List.cons_append,List.cons_append] at he
  obtain ⟨rfl,he⟩ := List.cons.inj he
  have hu' : (gs++(V::t)::hs).flatten = gs.flatten++(V::l)++es++vs := by
    simp only [List.flatten_append,List.flatten_cons,List.cons_append,he,List.append_assoc]
  rw [hu'] at hr' h₀ huse hband
  have H := hr'.support h₀ ⟨V,l,rfl,hW⟩
    h₂ h₃ huse hds hes hvs hband
  have hword : (gs.flatten ++ V::(t++hs.flatten)).map View.item =
      gs.flatten.map View.item ++ (V.item::l.map View.item) ++ es.map View.item ++
      vs.map View.item := by simp only [he,List.map_append,List.map_cons,List.append_assoc,
        List.cons_append]
  rw [hword] at hv hp hy ⊢
  exact rule.supported j hi hj a b x S _ _ _ _ _ hv hy hp ht H

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
