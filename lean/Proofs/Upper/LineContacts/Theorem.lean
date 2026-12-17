import Proofs.Upper.LineContacts.Nested
import Proofs.Upper.LineContacts.Count

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

namespace StockPath

variable {d n l p r s : ℕ} {m : Fin n → Stock d} {a b c f : Fin n → ℝ}
  {J : Finset (Fin d)} {α : Stock d} {i : Fin d} {k : Fin n} {x y t : ℝ}
variable {j u v : Fin n} {H : Space d}

theorem line_contacts : LineContacts := by
  intro d n H J α m hd hm hk
  obtain ⟨a,ha,ho,_⟩ := planar_stock J α m hk
  exact ⟨a,ha.toFeasible,ordered_lines hm hd ho,fun _ _ => ha.bound (Nat.lt_succ_self _)⟩

theorem single_visits : SingleVisits := by
  classical
  intro d n V J α m a τ l r hc hv
  let hits (i : Fin d) := univ.filter fun k => k ∈ touches J α m a l r i
  have hs : contacts J α m a l r ⊆ J.biUnion hits := by
    intro k hk
    obtain ⟨hl,hr,i,hi⟩ := contacts_iff.mp hk
    exact mem_biUnion.mpr ⟨i,hi.1,mem_filter.mpr ⟨mem_univ _,hl,hr,hi⟩⟩
  have hb (i) (hi : i ∈ J) : (hits i).card ≤ V := by
    have he : Set.InjOn τ ↑(hits i) :=
      (hv i hi).mono (by simp [hits])
    rw [← card_image_of_injOn he]
    exact (card_le_univ _).trans_eq (Fintype.card_fin V)
  have ht : (contacts J α m a l r).card ≤ J.card * V := by
    calc
      _ ≤ (J.biUnion hits).card := card_le_card hs
      _ ≤ ∑ i ∈ J, (hits i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ J, V := sum_le_sum hb
      _ = J.card * V := by simp
  exact (hc l r).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))

end StockPath
end VASS.Ordinary.Raw.Terminal
