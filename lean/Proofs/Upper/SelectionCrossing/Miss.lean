import Statements.SelectionCrossing
import Proofs.Upper.SelectionWord.Theorem
import Proofs.Upper.OuterPorts.Active

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G K w u v : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {J : Journey d} {P : Portion d} {ps : List (Portion d)}
    {Z : Finset (Fin d)} {t : List (Site d)} {i : Fin d}
    {js : List (Journey d)} {bs : List (Arc d)} {R : ℕ → ℕ} {n : ℕ} {e : Arc d}


theorem Responsive.rank (h : Responsive W H) (hi : i ∈ W) (hi' : i ∈ F) :
    1 ≤ rankOn H F := by
  obtain ⟨x,hx,he⟩ := h i hi
  rw [Outer.unit_value] at he
  have he' : silentSpace H F < H :=
    ⟨fun _ h => h.1, fun h => he ((h hx).2 _ hi')⟩
  have := dim_lt he'
  have := rank_sum H F
  omega

namespace WordCut

theorem after_edge (hn : ¬Reaches α u i B) (he : (e.change i).natAbs ≤ L) :
    Travel.Below {i} α (u++[e]) (B+L) := by
  intro a b hab j hj
  rw [Finset.mem_singleton.mp hj]
  have small (a b) (h : u = a ++ b) : α i + effect a i < B :=
    lt_of_not_ge fun h' => hn ⟨a,b,h,h'⟩
  rcases List.append_eq_append_iff.mp hab with ⟨c,rfl,hc⟩|⟨c,hc,_⟩
  · have hm := small u [] (List.append_nil _).symm
    rw [effect_append]
    have : (effect c i).natAbs ≤ L := by
      cases c with
      | nil => simp
      | cons f c =>
        have := (List.cons.inj hc).1
        have hs := (List.append_eq_nil_iff.mp (List.cons.inj hc).2.symm).1
        subst f c
        simpa using he
    omega
  · have := small a c hc
    omega

theorem afford (ha : A.Good G s h U) : h ≤ U := by
  obtain ⟨i,hi,hn⟩ := Finset.exists_of_ssubset ha.progress
  obtain ⟨u,v,he,ht⟩ := ha.hits i (Finset.mem_sdiff.mpr ⟨hi,hn⟩)
  exact Int.ofNat_le.mp (ht.trans (ha.below u v he i hi))

end WordCut
end VASS.Ordinary.Raw.Terminal
