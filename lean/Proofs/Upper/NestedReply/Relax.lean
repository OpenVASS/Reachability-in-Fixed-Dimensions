import Statements.NestedReply
import Proofs.Upper.NestedSelection.Theorem
import Proofs.Upper.RoomRequests.Theorem

/-! Single-window answers are allowed at every later height. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a f g z M N : ℕ}

theorem reply_stable : Stable (Reply G J C E) :=
  fun hM hh hp => part_reply (hp.part.relax le_rfl hM hh)

theorem Priced.nested (hp : Priced G J C n L r s h U c g) :
    NestedReply G J C n L r s h U c g := by
  intro R p q z hR hs ht K hn
  obtain ⟨x,y,hxy,h⟩ := hp R p q z hR hs ht hn
  exact ⟨x,y,hxy,NestedWindows.fixed reply_stable h⟩

theorem NestedReply.relax {c' g' : ℕ} (hp : NestedReply G J C n L r s h U c g)
    (hc : c ≤ c') (hg : elementary g n ≤ elementary g' n) :
    NestedReply G J C n L r s h U c' g' := by
  intro R p q z hR hs ht K hn
  have hK := Nat.succ_le_succ hg
  obtain ⟨x,y,hxy,h⟩ := hp R p q z hR hs ht
    ((Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right hK z)) p).trans hn)
  have hM := selectionCost.mono hc (le_refl r) hK (le_refl (L+R x))
  refine ⟨x,y,hxy,?_⟩
  apply (h.relax reply_stable hc (Nat.mul_le_mul hM hM) hM le_rfl).map
  intro _ _ _ _ he
  exact part_reply (he.part.relax (selectionCost.mono hc le_rfl hK le_rfl) le_rfl le_rfl)

theorem NestedRequests.relax {c' g' : ℕ} (hp : NestedRequests r b c g) (hc : c ≤ c')
    (hg : ∀ n, elementary g n ≤ elementary g' n) : NestedRequests r b c' g' := by
  intro d G H J C n L s h U hd hd' hl hv hg' hj hw ht ho hs
  exact (hp G H J C n L s h U hd hd' hl hv hg' hj hw ht ho hs).relax hc (hg n)

theorem merge_requests (h₃ : ThreeRequests) (h₄ : FurtherRequests) : AllRequests := by
  intro b
  obtain ⟨a,u,ha⟩ := h₃ b
  obtain ⟨c,g,hc⟩ := h₄ b
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨l,hl⟩ := (e.elementary u).add (e.elementary g)
  refine ⟨a+c,l,?_⟩
  intro r hr d
  have ht (n) : elementary u n + elementary g n ≤ elementary l n := hl n
  by_cases high : 4 ≤ r
  · exact NestedRequests.relax (hc r high) (Nat.le_add_left ..) (fun n => (Nat.le_add_left ..).trans (ht n))
  obtain rfl : r = 3 := by omega
  exact ha.relax (Nat.le_add_right ..) (fun n => (Nat.le_add_right ..).trans (ht n))

end VASS.Ordinary.Raw.Terminal.Outer
