import Proofs.Upper.Access.Cycles
import Proofs.Upper.Access.Residue
import Proofs.Upper.Depth.Both

/-! Return after the deep prefix. The suffix cost was fixed before
selecting that prefix. Its repetitions cancel the residue exactly. -/

namespace VASS.Ordinary.Access

variable {d D : ℕ} {G : List (Arc d)} {w u v : List (Arc d)} {p q : ℕ}

theorem neutral_back (h : Neutral D w) : Neutral D (back w) := by
  intro i
  rw [effect_back]
  simpa only [neg_zero] using (h i).neg

theorem neutralize (hd : 0 < D)
    (h : ∀ i, effect u i ≡ effect w i [ZMOD (D : ℤ)]) (v : List (Arc d)) :
    Neutral D (w ++ (v ++ copies (u ++ v) (D-1))) := by
  intro i
  rw [effect_append,effect_append,effect_copies,effect_append,← add_assoc]
  have he := ((h i).add_right (effect v i)).mul_left ((D-1 : ℕ) : ℤ)
  apply ((Int.ModEq.refl _).add he).trans
  rw [Int.natCast_sub hd,Int.natCast_one,sub_mul,one_mul]
  apply Int.modEq_zero_iff_dvd.mpr
  exact ⟨effect w i+effect v i,by ring⟩

theorem return_word {Q : Finset ℕ} (hq : ∀ a ∈ G, a.src ∈ Q) (hd : 0 < D)
    (h : Walk G p w q) (hr : ReachControl G q p) :
    ∃ s, Walk G q s p ∧ s.length ≤ extra Q.card d D ∧ Neutral D (w ++ s) := by
  obtain ⟨u,hu,hl,hm⟩ := shorten G Q D hd hq p q w h
  obtain ⟨v,hv,hv'⟩ := hr.short hq
  refine ⟨_,hv.append ((hu.append hv).copies (D-1)),?_,neutralize hd hm v⟩
  rw [List.length_append,copies_length,List.length_append]
  exact Nat.add_le_add hv' (Nat.mul_le_mul_left _ (Nat.add_le_add hl hv'))

theorem fixed_access : FixedAccess := by
  intro d G Q V D H hb hd B A x y w hw hr hp
  obtain ⟨u,z,hu,he,hl,hz⟩ := Depth.original hb hw hp
  obtain ⟨s,hs,hc,hn⟩ := return_word (Q := Q) (fun a ha => (hb a ha).1) hd
    hu.walk (he.symm ▸ hr : ReachControl G z.pc x.pc)
  have ha : Depth.Deep (H+V*s.length) z :=
    fun i => (Nat.add_le_add_left (Nat.mul_le_mul_left V hc) _).trans (hz i)
  obtain ⟨t,ht,hq,hf⟩ := Depth.pay hs hb ha
  exact ⟨u ++ s,t,hu.append ht,hq,hn,hf,List.length_append.le.trans
    (Nat.add_le_add hl hc)⟩

end VASS.Ordinary.Access
