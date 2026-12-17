import Proofs.Upper.Blocks.Circulations

namespace VASS.Ordinary

variable {d p q r n m V : ℕ} {G P Q t u v w g : List (Arc d)} {a : Arc d}
    {S : Finset (Fin d)} {x y : Row d}
variable {L M B : ℕ} {cs : List (List (Arc d))}

namespace Block

theorem empty (G : List (Arc d)) (S : Finset (Fin d)) (B : ℕ) : Block G S B [] :=
  ⟨List.nil_subset _,.refl _,Nat.zero_le _,fun _ _ => effect_nil _⟩

theorem mono (h : Block G S B w) (he : B ≤ M) : Block G S M w :=
  { h with length := h.length.trans he }

theorem append (h : Block G S B u) (g : Block G S M v) : Block G S (B+M) (u ++ v) :=
  ⟨List.append_subset.mpr ⟨h.sub,g.sub⟩,h.balanced.append g.balanced,
    by rw [List.length_append];exact Nat.add_le_add h.length g.length,h.zero.append g.zero⟩

theorem copies (h : Block G S B w) (m : ℕ) : Block G S (m*B) (Ordinary.copies w m) :=
  ⟨copies_subset h.sub _,h.balanced.copies _,
    by rw [copies_length];exact Nat.mul_le_mul_left _ h.length,h.zero.copies _⟩

theorem cover (hp : w.Perm cs.flatten) (hs : ∀ b ∈ cs, Block G S B b)
    (u : List (Arc d)) (hu : u ⊆ w) :
    ∃ t, Block G S (u.length*B) t ∧ t ⊆ w ∧ u ⊆ t := by
  induction u with
  | nil => exact ⟨[],empty ..,List.nil_subset _,List.nil_subset _⟩
  | cons a u ih =>
    obtain ⟨ha,hu⟩ := List.cons_subset.mp hu
    obtain ⟨t,ht,hm,hv⟩ := ih hu
    obtain ⟨b,hb,ha⟩ := List.mem_flatten.mp (hp.subset ha)
    have he : b ⊆ w := fun _ h => hp.symm.subset (List.mem_flatten.mpr ⟨_,hb,h⟩)
    rw [List.length_cons,Nat.succ_mul]
    exact ⟨t ++ b,ht.append (hs _ hb),List.append_subset.mpr ⟨hm,he⟩,
      List.cons_subset.mpr ⟨List.mem_append_right _ ha,fun _ h => List.mem_append_left _ (hv h)⟩⟩

end Block

theorem small_circulations : SmallCirculations := by
  intro d G p w S L V hl hv hw hz
  obtain ⟨bs,hp,hb⟩ := hw.blocks hl hv hz
  have hu : w.dedup ⊆ w := fun _ h => List.mem_dedup.mp h
  have hm := (clamp_length (List.nodup_dedup w) (hu.trans hw.subset)).trans hl
  obtain ⟨t,ht,hs,hf⟩ := Block.cover hp hb w.dedup hu
  exact ⟨⟨_,hp,hb⟩,_,ht.mono (Nat.mul_le_mul_right _ hm),hs,fun _ h => hf (List.mem_dedup.mpr h)⟩

end VASS.Ordinary
