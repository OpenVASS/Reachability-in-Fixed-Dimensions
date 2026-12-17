import Proofs.Upper.LowGroups.Project

namespace VASS.Ordinary.Travel

variable {d p L H B n q r k T : ℕ} {G u v w t z y : List (Arc d)}
  {S : Finset (Fin d)} {x : Row d} {D : Lift d} {J : Type}

namespace Pricing

variable {Q : Query d J} {A : J → Arc d → ℤ}
  {bs cs zs : List (List (Arc d))}

theorem selected (h : Tracks D G p w S x) (hv : BoundUpdates D.graph L)
    (he : Ends D x (endSize d L L H)) (hz : Restores S w)
    (hb : ∀ b ∈ bs, WeakBlock D.graph S A B b)
    (hq : 1 ≤ q) (hs : zs ⊆ bs.map (List.map (relabel D.control)))
    (hl : zs.flatten.length ≤ q*w.length) (r : ℕ) :
    let k := buffer d L H (q*w.length) r
    ∃ y, Return G S S x p y ∧
      y.Perm (copies (copies w q) k ++ copies zs.flatten (k*r)) := by
  obtain ⟨cs,hc,rfl⟩ := choose_sources hs
  rw [← List.map_flatten,List.length_map] at hl
  obtain ⟨ht,hd⟩ := h.repeated hz hq
  obtain ⟨y,hy,hp⟩ := h.fill hv he ht hd (WeakBlock.subsum hb hc hl) r
  have hu := hp.map (relabel D.control)
  rw [List.map_append,copies_map,copies_map,copies_map,h.word,List.map_flatten] at hu
  exact ⟨_,h.project hy,hu⟩

theorem combine (hw : w.Perm u) (hp : z.Perm (copies (copies w q) k ++ copies t (k*r)))
    (hy : y.Perm (copies u q ++ z)) : y.Perm (mixture (copies u q) t k r) := by
  rw [mixture,copies_succ,List.append_assoc]
  exact hy.trans ((hp.trans ((copies_perm (copies_perm hw q) k).append_right _)).append_left _)

theorem mixture_pos (hu : 0 ≤ reading (A j) u) (ht : 0 ≤ reading (A j) t)
    (hy : y.Perm (mixture (copies u q) t k r)) : 0 ≤ reading (A j) y := by
  rw [reading_perm _ hy,mixture,reading_append,reading_copies,reading_copies,reading_copies]
  exact add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) hu))
    (mul_nonneg (by positivity) ht)

end Pricing

end VASS.Ordinary.Travel
