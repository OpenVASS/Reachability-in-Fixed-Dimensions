import Proofs.Upper.CardSelection.Word

/-! The upper estimate uses only the number of tests. Both the
current test count and the cost of the next plan remain uniform
in the index of the call. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

variable {U E n' : ℕ} {J : Finset (Fin d)}

theorem card_selection : CardSelection := by
  obtain ⟨e,b,he⟩ := positive_selection
  obtain ⟨f,g,hw⟩ := word_frame e
  refine ⟨e,b,f,g,?_⟩
  intro c hc
  constructor
  · intro j hj d L a l X h G A H T x m sc hd hl ho hp hX
    obtain ⟨D,hD,Z,y,sc',hr,hs,hz,hy,hpay,heq,hfree⟩ := card_frame sc ho hp
    have hq := (full_on_support (projected_support (silentSpace Z A.waiting) D)).1.trans
      (Finset.card_le_card hD)
    have h₁ := he j hj G A Z D y m sc' hs hz
      ((Nat.add_le_add hr.le hq).trans hd) hl ho hy hpay hX (h := h)
    exact (h₁.recover heq hfree).relax hc le_rfl le_rfl le_rfl
  intro d r L a l P n k G A H T x m R hr sc hd hn hP hk halt hpo ho hp hR p q z hl
  obtain ⟨D,hD,Z,y,sc',he',hs,hz,hy,hpay,heq,hfree⟩ := card_frame sc ho hp
  have hq := (full_on_support (projected_support (silentSpace Z A.waiting) D)).1.trans
    (Finset.card_le_card hD)
  obtain ⟨i,t,hi,h₁⟩ := hw G A Z D y m R hr (he (r-1) (by omega)) sc' hs hz
    ((Nat.add_le_add he'.le hq).trans hd) hn hP hk halt hpo ho hy hpay hR p q z hl
  rw [one_mul] at h₁
  exact ⟨i,t,hi,(h₁.recover heq hfree).relax hc le_rfl le_rfl le_rfl⟩

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
