import Proofs.Upper.UniformGain.Threshold
import Proofs.Upper.Approximate.Theorem

namespace VASS.Ordinary.Travel
open Linear

variable {d p q L V M E k N B : ℕ} {G w u v b : List (Arc d)} {S C U : Finset (Fin d)}
    {a : Loop d} {l : List (Loop d)}

def Pays (d V k E : ℕ) (b e : Row d) :=
  ∀ i, (E : ℤ) * (k * b i) ≤ E * e i + V*k

theorem pays (hv : BoundUpdates G V) (hs : u ⊆ G)
    (hh : E * u.length ≤ k) (hp : v.Perm (copies b k ++ u)) :
    Pays d V k E (effect b) (effect v) := by
  intro i
  have hb := effect_bound hs i V (fun a ha => hv a ha i)
  have hl : E*(effect u i).natAbs ≤ V*k := by
    apply (Nat.mul_le_mul_left _ hb).trans
    rw [← Nat.mul_assoc,Nat.mul_comm _ V]
    exact Nat.mul_le_mul_left _ hh
  have he : -(E : ℤ) * effect u i ≤ V*k := by
    rw [neg_mul,← mul_neg]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs _) (Int.natCast_nonneg E)).trans
      (by rw [← Int.natCast_natAbs];exact_mod_cast hl)
  rw [effect_perm hp,effect_append,effect_copies,mul_add]
  rw [neg_mul] at he
  omega

structure Available (G : List (Arc d)) (S C : Finset (Fin d)) (l : List (Loop d))
    (B N V k E : ℕ) (b : List (Arc d)) : Prop where
  size : ∀ i, (effect b i).natAbs ≤ B*V
  visit : ∃ a : Loop d, a.valid G S C ∧ a.fromOld l ∧ a.word.length ≤ N ∧
    Pays d V k E (effect b) a.gain

theorem available (hl : G.length ≤ L) (hv : BoundUpdates G V) (hsc : S ⊆ C)
    (ha : a.valid G S C) (ho : a ∈ l)
    (hs : ∀ i, a.entry i ≤ M ∨ (cutoff d L V M E : ℤ) ≤ a.entry i) :
    ∃ bs : List (List (Arc d)), a.word.Perm bs.flatten ∧
      ∀ b ∈ bs, Available G S C l (pieceSize d L V M) (returnSize d L V M E) V
        (multiplier d L V M E) E b := by
  obtain ⟨_,bs,r,hp,he,hr,_,hb⟩ :=
    approximate_return G a.base a.word S C a.entry L V M E hl hv hsc ha (fun i _ => hs i)
  refine ⟨bs,hp,?_⟩
  intro b h
  obtain ⟨ht,v,hw,hn,hv'⟩ := hb b h
  have hsub := (show Return G S C a.entry a.base a.word from ha).trace.subset
  refine ⟨?_,⟨a.base,a.entry,v⟩,hw,⟨a,ho,rfl,rfl,?_⟩,hn,pays hv (hr.trans hsub) he hv'⟩
  · intro i
    exact (effect_bound (ht.sub.trans hsub) i V (fun _ e => hv _ e i)).trans
      (Nat.mul_le_mul_right _ ht.length)
  · exact hv'.subset.trans (List.append_subset.mpr ⟨copies_subset ht.sub _,hr⟩)

end VASS.Ordinary.Travel
