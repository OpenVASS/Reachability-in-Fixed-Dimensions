import Statements.Junction
import Proofs.Upper.Strip.Theorem

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : Arc d}

theorem Shallow.initial (h : Shallow G B x w) (hn : w ≠ []) : Low G B x :=
  h [] _ x rfl hn (.nil _)

theorem Shallow.left (h : Shallow G B x (u ++ v)) : Shallow G B x u := by
  rintro a b y rfl hn hh
  exact h a (b ++ v) y (List.append_assoc ..) (fun e => hn (List.append_eq_nil_iff.mp e).1) hh

theorem Shallow.right (h : Shallow G B x (u ++ v)) (hu : Run G x u y) : Shallow G B y v := by
  rintro a b z rfl hn hh
  exact h (u ++ a) b z (List.append_assoc ..).symm hn (hu.append hh)

theorem Shallow.tail (h : Shallow G B x (a::w)) (ha : a ∈ G) (hf : a.Fires x y) :
    Shallow G B y w := Shallow.right (u := [a]) h (.single ha hf)

theorem Strip.change (h : Strip G x w j B) (he : Parallel G j i) : Strip G x w i B := by
  intro u v a hw hv hu
  obtain ⟨l,hl,hb⟩ := h _ _ _ hw hv hu
  exact ⟨l,hl.trans he,hb⟩

theorem Strip.prepend (h : Strip G y w i B) (ha : a ∈ G) (hf : a.Fires x y)
    (he : x.stock i < B) : Strip G x (a::w) i B := by
  rintro (_|⟨e,u⟩) v z hh hn hu
  · cases hu
    exact ⟨i,.refl _ _,he⟩
  · obtain ⟨rfl,hv⟩ := List.cons.inj hh
    exact h u v z hv hn (Run.cut_unique (u := [a]) hu (.single ha hf))

def Break (G : List (Arc d)) (B : ℕ) (x : Config d) (w : List (Arc d)) :=
  ∃ u v y, w = u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧ Run G x u y ∧ Junction G B y

theorem alternative (hv : BoundUpdates G L) (hw : Run G x w y)
    (hs : Shallow G B x w) (hi : Live G i) (hb : x.stock i < B) :
    Strip G x w i B ∨ Break G (B+L) x w := by
  induction hw generalizing i with
  | nil =>
    exact .inl (by intro u v _ e hn;exact False.elim (hn (List.append_eq_nil_iff.mp e.symm).2))
  | @cons x z y a w ha hf hw ih =>
    have h := hs.tail ha hf
    by_cases hn : w = []
    · subst w
      exact .inl (Strip.prepend
        (by intro u v _ e hn;exact False.elim (hn (List.append_eq_nil_iff.mp e.symm).2)) ha hf hb)
    obtain ⟨j,hj,hz⟩ := h.initial hn
    by_cases hp : Parallel G j i
    · rcases ih h hj hz with ht | ⟨u,v,t,rfl,hu,hv,hh,hg⟩
      · exact .inl ((ht.change hp).prepend ha hf hb)
      · exact .inr ⟨a::u,v,t,rfl,List.cons_ne_nil _ _,hv,.cons ha hf hh,hg⟩
    · refine .inr ⟨[a],w,z,rfl,List.cons_ne_nil _ _,hn,.single ha hf,j,i,hj,hi,hp,
        hz.le.trans (Nat.le_add_right ..),?_⟩
      have := hf.2.2 i
      have := hv a ha i
      omega

end VASS.Ordinary.Raw.Plane
