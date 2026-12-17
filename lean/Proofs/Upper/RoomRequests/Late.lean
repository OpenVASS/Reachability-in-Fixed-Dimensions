import Proofs.Upper.RoomRequests.Pad
import Proofs.Upper.RankDefect.Chunk
import Proofs.Upper.RoomPayment.Chunk

/-! A proper drop of the actual cycle space lowers the silent rank to
two. In the full case the graph itself supplies small generators,
including when no bound on the ambient space was provided. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a f g z : ℕ}

open Scales

theorem room_late (hh : RoomPayment d r) (b : ℕ) :
    ∃ c g, ∀ (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (C : Chunk d) (n L P s h U : ℕ),
      2 ≤ r → d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L → BoundUpdates G L →
      cycleSpace G ≤ H → Supported J H → Responsive J H →
      Late G H J C P (elementary b (L+s)) r (d+P+1) L s h U →
      Priced G J C n L r s h U c g := by
  obtain ⟨a,g,ha⟩ := room_request hh b
  obtain ⟨f,hf⟩ := pick
  obtain ⟨u,hu⟩ := cross_at
  obtain ⟨l,hl⟩ := window_budget d g
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨v,hv⟩ := e.add (e.mul e)
  refine ⟨(a+u+1+v+1)+f,l,?_⟩
  intro G H J C n L P s h U hr hd hp hd' hp' hlen hV hg hj hw h₀
  have hk := (hl n P hd hp).2.1
  by_cases he : cycleSpace G = H
  · let M := L+L*L
    have hM : L ≤ M := Nat.le_add_right ..
    have he' : M ≤ elementary v (L+s) := (show M ≤ elementary v L from hv L).trans
      (elementary_mono _ (Nat.le_add_right ..))
    have hs : SmallSpace H M := he ▸ cycle_size hlen hV
    have hprice : Priced G J C n M r s h U (a+u) l := by
      apply Priced.of_request hk
      intro R p q hR h₁ h₂
      subst s h
      have hv' : BoundUpdates G M := fun _ e i => (hV _ e i).trans hM
      by_cases hit : Crosses G H C r (R p+M) (R q)
      · have h := hu G H J C M _ _ U r (elementary l n + 1) (hd'.trans hM)
          (hlen.trans hM) hv' hg h₀.good hr (Nat.succ_pos _) hit
        exact fixed (h.relax (selectionCost.mono (Nat.le_add_left ..) le_rfl le_rfl le_rfl)
          (selectionCost.mono (Nat.le_add_left ..) le_rfl le_rfl le_rfl) le_rfl)
          (shrinks G J C _ (Scales.budget_mono _ _ _ _ hR) hR)
      apply (ha G H J C n M P U R p q _ hd hp (hd'.trans hM) (hp'.trans hM) (hlen.trans hM)
        hv' hg hs hj hw hr hR hk (h₀.enlarge_size hM hit)).map le_rfl
      intro i j h
      exact h.relax (selectionCost.mono (Nat.le_add_right ..) le_rfl le_rfl le_rfl)
        (selectionCost.mono (Nat.le_add_right ..) le_rfl le_rfl le_rfl) le_rfl
    exact (hprice.expand hr he').relax (Nat.le_add_right ..) le_rfl
  have hdim := dim_lt (lt_of_le_of_ne hg he)
  have hh' : dimension (silentSpace (cycleSpace G) C.waiting) ≤ 2 := by
    have := rank_sum H C.waiting
    have := rank_sum (cycleSpace G) C.waiting
    have := h₀.projected
    have := h₀.actual
    have := h₀.silent
    omega
  have hs : StockPath.contactCost d ≤ elementary l n + 1 :=
    (show StockPath.contactCost d ≤ per_chunk d g n P by unfold per_chunk;omega).trans hk
  have hu : Priced G J C n L r s h U f l := by
    apply Priced.of_request hs
    intro R p q hR h₁ h₂
    subst s h
    exact hf G (cycleSpace G) J C L U R p q r _ hd' hlen hV (fun _ _ h => closed_space h)
      h₀.good hr (Nat.succ_pos _) (.inl (.inr hh')) hR
  exact hu.relax (Nat.le_add_left ..) le_rfl

end VASS.Ordinary.Raw.Terminal.Outer
