import Proofs.Upper.TreePrice.Score

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Finset Matrix

open Linear.Tree

theorem tree_price : TreePrice := by
  classical
  intro d I J K O N P iK iI iJ iO iN iP S t c A V U ρ b θ p h E M D R x hs hc hr hb ht hx
  obtain ⟨s,y,_,hn,hy,_,he⟩ := tree_sparsity p h c ∅ univ (values t A)
    (difference t V U S.coeff E θ) (2*θ*priceWeight S.coeff*E) x hc
    (fun a _ i hi => by simp [values,column,(hr a).outside i hi]) (fun a _ => hx a)
  have est := tree_estimate_of_card (t:=fun a : ↥s => t a) (c:=fun a => c a)
    (A:=fun a => A a) (V:=fun a => V a) (U:=fun a => U a) (x:=fun a => y a)
    hs (fun a => hr a) (by simpa using hn) hb ht (fun a => hy a a.property)
  rw [estimate_iff,← he,score_subtype]
  exact estimate_iff.mp est

end VASS.Ordinary.Travel.Pricing.Shorten
