import Proofs.Upper.RetainStock.Pay
import Proofs.Upper.RetainStock.Cuts

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}

theorem retain_stock : RetainStock := by
  intro d P G A T K hk h a b c cs ds Ω x hc hd hu hf hp
  obtain ⟨us,r,hv,hr,hs,hg⟩ := first h hk hc hp.first (fun _ _ => le_rfl)
  obtain ⟨t,ht,ht',he⟩ := hr.pay hu hf hd hp.last (w := 0)
    (fun _ _ => le_rfl) (by simp)
  rw [add_zero] at ht'
  exact ⟨us,r,t,hv,hr,hg,ht,hs.append ht',hr.transfer he⟩

end Retain
end VASS.Ordinary.Raw.Terminal
