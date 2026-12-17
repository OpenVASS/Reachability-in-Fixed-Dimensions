import Proofs.Upper.StockCredit.Visit

/-! For cancellation it suffices that the buffer on the omitted coordinates
vanish. The movements on retained coordinates may have positive variation. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P a b i j h M N n : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {I : Letter d P} {D R : Finset (Fin d)} {x y c : Stock d}
  {m p q f g u v r s t : List (Stock d)} {α β δ ε : ℝ}

theorem Exchanges.outside {l : Fin d} (he : Exchanges H R u v) (hs : Supported D H)
    (hi : l ∉ D) : u.sum l = 0 ∧ v.sum l = 0 ∧ expense u l = 0 ∧ expense v l = 0 := by
  induction he with
  | nil => simp
  | cons hh _ ih =>
    simp only [List.sum_cons,expense_cons,Pi.add_apply,Linear.Selection.variation,
      hs _ hh.1 _ hi,hs _ hh.2.1 _ hi,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2,zero_add,abs_zero,
      and_self]

theorem Receipt.cancel_buffer (hr : Receipt H D R p q f g u v) (hs : Supported D H)
    (hz : reserveCost D R u v ≤ 0) : Preserves p q := by
  have aux (l : Fin d) : q.sum l = p.sum l ∧ expense q l ≤ expense p l := by
    by_cases hi : l ∈ D
    · obtain ⟨ht,hv⟩ := hr.bounds hi
      have h₀ : reserveCost D R u v l ≤ 0 := hz l
      exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp (ht.trans h₀)),
        hv.trans (add_le_of_nonpos_right h₀)⟩
    obtain ⟨hu,hv,hu',hv'⟩ := hr.limited.outside hs hi
    have hf := hr.free.identical hs
    have he := congrFun hr.balance.1 l
    have hc := hr.balance.2 l
    simp only [List.sum_append,expense_append,Pi.add_apply,hf,hu,hv,hu',hv',add_zero] at he hc
    exact ⟨add_right_cancel he,le_of_add_le_add_right hc⟩
  exact ⟨funext (fun l => (aux l).1),fun l => (aux l).2⟩

theorem Clients.cancel_buffer (hc : Clients H D x p q c α u v) (hs : Supported D H)
    (hz : c ≤ 0) : Preserves p q ∧ Ledger.Paid D x q := by
  refine ⟨?_,hc.paid.mono (fun l _ => add_le_of_nonpos_right (hz l))⟩
  induction hc with
  | nil => exact .refl _
  | @cons R x p q f g u v p' q' c α s t he _ _ ht ih =>
    have hz₁ := (le_add_of_nonneg_right ht.cover.1).trans hz
    have hz₂ := (le_add_of_nonneg_left (reserve_nonneg D R u v)).trans hz
    exact (he.cancel_buffer hs hz₁).append (ih hz₂)

end VASS.Ordinary.Raw.Terminal.Redemption
