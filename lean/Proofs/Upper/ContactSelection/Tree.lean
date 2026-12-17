import Proofs.Upper.ContactSelection.Split

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

namespace StockPath

variable {d n l p r s : ℕ} {m : Fin n → Stock d} {a b c f : Fin n → ℝ}
  {J : Finset (Fin d)} {α : Stock d} {i : Fin d} {k : Fin n} {x y t : ℝ}
variable {j u v : Fin n} {H : Space d}
variable {V E N B M : ℕ} {τ : Fin n → Fin V} {I : Finset (Fin d)}

def Separated (J : Finset (Fin d)) (α : Stock d) (m : Fin n → Stock d)
    (a : Fin n → ℝ) (τ : Fin n → Fin V) (l r : ℕ) (I : Finset (Fin d)) :=
  ∀ i ∈ J, i ∉ I → Set.InjOn τ (touches J α m a l r i)

theorem Separated.remove {x y : ℕ} (hs : Separated J α m a τ l r (insert i I))
    (hl : l ≤ x) (hr : y ≤ r) (hi : Set.InjOn τ (touches J α m a x y i)) :
    Separated J α m a τ x y I := by
  intro j hj hn
  by_cases h : j = i
  · exact h.symm ▸ hi
  apply (hs j hj (by simp [h,hn])).mono
  exact fun _ hz => ⟨hl.trans hz.1,hz.2.1.trans_le hr,hz.2.2⟩

theorem tree (ho : OrderedLines J α m a)
    (hc : ∀ l r, (active a l r).card ≤ ((contacts J α m a l r).card + 1) * (2*d))
    (hs : Separated J α m a τ l r I) :
    ∃ N, Decisions m a τ ((J.card*V+1)*(2*d)) l r N ∧ 2*N+1 ≤ 3^I.card := by
  classical
  induction I using Finset.induction_on generalizing l r with
  | empty =>
    exact ⟨0,.leaf (single_visits J α m a τ l r hc (fun i hi => hs i hi (notMem_empty _))),
      by simp⟩
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi,pow_succ]
    by_cases hn : Set.InjOn τ (touches J α m a l r i)
    · obtain ⟨N,ht,hN⟩ := ih (hs.remove le_rfl le_rfl hn)
      exact ⟨N,ht,by omega⟩
    obtain ⟨j,u,v,k,h,hl,hm,hr⟩ := split ho hn
    have hj : l ≤ j.val := h.first
    have hu : j.val ≤ u.val := h.left
    have hv : u.val < v.val := h.inside
    have hk : v.val ≤ k.val := h.right
    have hr' := h.last
    obtain ⟨X,hX,h₁⟩ := ih (hs.remove le_rfl (by omega) hl)
    obtain ⟨Y,hY,h₂⟩ := ih (hs.remove (by omega) (by omega) hm)
    obtain ⟨Z,hZ,h₃⟩ := ih (hs.remove (by omega) le_rfl hr)
    exact ⟨_,.test h hX hY hZ,by omega⟩

theorem contact_selection : ContactSelection := by
  intro d n H J α m hd hm hk
  obtain ⟨a,ha,ho,hc⟩ := line_contacts H J α m hd hm hk
  exact ⟨a,ha,fun τ l r => tree (τ := τ) (l := l) (r := r) ho hc (I := J) (fun _ h hn => (hn h).elim)⟩

end StockPath
end VASS.Ordinary.Raw.Terminal
