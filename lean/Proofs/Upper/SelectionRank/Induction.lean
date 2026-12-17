import Proofs.Upper.SelectionRank.Data

namespace VASS.Ordinary.Raw.Terminal.Heights

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r X : ℕ} {H : ℕ → Space d} {s : ℕ → Config d}

open Function Budget

theorem stages (hr : 2 ≤ r) (h : PaidRank c r)
    (hR : ∀ p, dimension (H p) ≤ r+1) (hm : ∀ p, SmallSpace (H p) M)
    (hs : Stream H s V n) (hd : d ≤ X) (hM : M ≤ X) (hv : V ≤ X)
    (hx : c+5 ≤ X) (hi : Linear.Bounded X (s 0).stock)
    (hl : (seen s n).card ≤ m) (hc : m ≤ X) :
    ∀ a ≤ n, Linear.Bounded ((F r)^[(c+5)*m] X) (s a).stock := by
  induction m generalizing n with
  | zero =>
    exact ((Finset.card_pos.mpr ⟨_,visited le_rfl⟩).not_ge hl).elim
  | succ m ih =>
    let Y := (F r)^[(c+5)*m] X
    have hy : X ≤ Y := grow ..
    have hb := firstAt_bound hs (hi.mono hy) hl
      (fun b hb hc' => ih (hs.prefix hb.le) hc' (by omega) b le_rfl)
    obtain ⟨K,u,hu,he,hr',hm',hl'⟩ := hs.refine hR hm hb
    obtain ⟨hgen,hnum⟩ := stage_data hr (hd.trans hy) (hM.trans hy)
      (hl.trans (hc.trans hy)) (hv.trans hy) (by omega)
    have hz := hy.trans (grow r 5 Y)
    intro a ha
    rw [Nat.mul_succ,Nat.add_comm,iterate_add_apply,iterate_add_apply,← he a]
    exact h hr' hm' hu (hd.trans hz) hgen (hv.trans hz) (hl'.trans hnum)
      (hx.trans hz) (he 0 ▸ hi.mono hz) a ha

theorem PaidRank.next (hr : 2 ≤ r) (hc : 2 ≤ c) (h : PaidRank c r) :
    PaidRank c (r+1) := by
  intro d M V n X H s hR hm hs hd hM hv hl hx hi a ha
  have h₀ : (c+5)*(seen s n).card ≤ F (r+1) X :=
    (F_two_mul hx hl).trans (F_index (by omega) X)
  have h₁ : (F r)^[(c+5)*(seen s n).card] X ≤ F (r+1) (F (r+1) X) :=
    iter_both (le_refl r) (Nat.le_succ_of_le h₀) (le_F _ _)
  exact (stages hr h hR hm hs hd hM hv hx hi le_rfl hl a ha).mono
    (h₁.trans (iterate_nat_le (le_F (r+1)) hc X))

theorem all_ranks : ∃ c, ∀ r ≥ 2, PaidRank c r := by
  obtain ⟨c,hc,h⟩ := planar_paid
  refine ⟨c,fun r hr => ?_⟩
  induction r,hr using Nat.le_induction with
  | base => exact h
  | succ _ hr ih => exact ih.next hr hc

end VASS.Ordinary.Raw.Terminal.Heights
