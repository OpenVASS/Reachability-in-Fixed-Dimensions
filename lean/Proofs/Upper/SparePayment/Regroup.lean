import Statements.SparePayment
import Proofs.Upper.SparePayment.Cost
import Proofs.Upper.QuietPayment.Cost
import Proofs.Upper.VisitSlices.Theorem

/-! Replace the visit boundaries by actual component boundaries without changing a single movement. A factor for the new visit count is absorbed in the site estimate. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
    {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
    {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
    {m : List (Stock d)} {α : Stock d} {v : Stock d}

open Retain Redemption Linear.Ledger

variable {a b t' j D M X N : ℕ} {T : Finset (Fin d)}
    {cs ds us vs : List (Visit d P)} {V' : Visit d P} {x' : Stock d}

theorem visits_end (hv : Visits G C a b cs) (h : a < b) :
    b ≤ C.word.length+1 := by
  induction hv with
  | nil => omega
  | cons hc hv ih =>
    rcases hv.le.eq_or_lt with rfl|hlt
    · exact Nat.succ_le_succ hc.end_le
    exact ih hlt

theorem regroup (hl : G.length ≤ L) (hr : Run G C.start C.word C.finish)
    (ha : Alphabet G P) (hv : Visits G C a b cs) (hab : a < b) :
    ∃ ds : List (Visit d P), Visits G C a b ds ∧ PoolsAt G C ds ∧ ds.length ≤ L+1 ∧
      moves ds = moves cs := by
  obtain ⟨vs,hvs,hlen,hp⟩ := pool_components hr ha.1
    (fun Z hz => (ha.2 G (List.Subset.refl _) Z hz).1)
  have he := visits_end hv hab
  obtain ⟨ds,hds,hd,hm,hi⟩ := hp.slice hvs (Nat.zero_le _) (by omega : a ≤ b-1)
    (by omega) (hv.source hab)
  rw [show b-1+1=b by omega] at hds
  have hd' : ds.length ≤ vs.length := by simpa only [List.length_map] using hi.length_le
  exact ⟨ds,hds,hd,hd'.trans (hlen.trans (Nat.succ_le_succ hl)),hm⟩

theorem Alphabet.Ask.regroup (hr : 2 ≤ r) (hk : 1 ≤ k) (hc : 1 ≤ c)
    (hn : ds.length ≤ L+1) (he : moves ds = moves cs) (hs : cs ≠ [])
    (h : Alphabet.Ask G C T x' a b ds (fun v => selectionCost c r k (L+s+v)) R p q k) :
    Alphabet.Ask G C T x' a b cs (fun v => selectionCost (c+1) r k (L+s+v)) R p q k := by
  intro i j z hi hj hw
  obtain ⟨u,v,h₀,h₁⟩ := h i j z hi hj hw
  refine ⟨u,v,h₀,?_⟩
  intro l t hl ht hlt
  have hp := h₁ l t hl ht hlt
  rw [he] at hp
  exact hp.relax (selectionCost.mono (Nat.le_succ _) le_rfl le_rfl le_rfl) le_rfl
    ((site_total hr hk (by omega : ds.length ≤ L+s+R u+c)).trans
      (Nat.le_mul_of_pos_left _ (List.length_pos_of_ne_nil hs)))

end VASS.Ordinary.Raw.Terminal.Outer
