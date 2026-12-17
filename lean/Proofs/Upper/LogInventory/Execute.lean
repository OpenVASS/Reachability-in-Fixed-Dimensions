import Proofs.Upper.LogInventory.Connect
import Proofs.Upper.Carrier.Theorem
import Proofs.Upper.Raw.End

namespace VASS.Ordinary.Raw.Logarithmic

open Rounding Chain
variable {d k b U R K L N M B m : ℕ} {G T W w u v : List (Arc d)}
    {x y z a c : Config d} {i l : Fin d} {S : Finset (Fin d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n r : I → ℕ}
    {J : Journey d} {A E : End d} {P : Sheet d}

theorem enlarge (h : Carrier G x.pc i C T k) (he : k ≤ K) : Carrier G x.pc i C T K := by
  refine ⟨h.tour,h.length.trans he,h.drift,fun n => ?_⟩
  obtain ⟨w,hw,hl,ha,hb⟩ := h.batch n
  exact ⟨w,hw,hl,ha,fun u v e => by have := hb u v e;omega⟩

theorem inventory : Inventory := by
  intro d I _ G x y S i A E C T W n k b U R hk hb hl hv hC hs ht ht' hw hw'
    hA hE hx hy ma me K hd hn he hN
  have hv' : BoundUpdates G b := fun _ h _ => (hv _ h _).trans hb
  obtain ⟨a,ha,h₁,h₂⟩ := hA.execute hv' Nat.zero_lt_one hx (by rw [one_mul];exact ma)
  obtain ⟨c,hr,h₃,h₄⟩ := hE.execute (Travel.reverse_update hv')
    Nat.zero_lt_one hy (by rw [one_mul];exact me)
  have hc := hr.reverse
  rw [back_back] at hc
  simp only [one_mul] at h₂ h₄
  obtain ⟨V,hV⟩ := protected_tour G T _ k i C hl hv ht ht' hC.simple hs
  have hK : k ≤ K := Nat.le_add_right ..
  have hV' : Carrier G x.pc i C V K := enlarge hV (Nat.le_add_left ..)
  exact connect (hk.trans_le hK) (hl.trans hK) (fun _ h _ => (hv _ h _).trans hK)
    hC (hs.trans hK) hV' hw (hw'.trans hK) hd hn he hN hx.1 ha hc h₁ h₃
    (by simpa using hA.length Nat.zero_lt_one)
    (by simpa using hE.length Nat.zero_lt_one) h₂ h₄

end VASS.Ordinary.Raw.Logarithmic
