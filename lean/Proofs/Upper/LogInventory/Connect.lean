import Proofs.Upper.LogInventory.Cost
import Proofs.Upper.Line.Guards
import Proofs.Upper.Raw.Inventory
import Proofs.Upper.Rounding.Floors

namespace VASS.Ordinary.Raw.Logarithmic

open Rounding Chain
variable {d k b U R K L N M B m : ℕ} {G T W w u v : List (Arc d)}
    {x y z a c : Config d} {i l : Fin d} {S : Finset (Fin d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n r : I → ℕ}
    {J : Journey d} {A E : End d} {P : Sheet d}

theorem transfer (hv : BoundUpdates G k)
    (he : Eligible G x.stock y.stock i C n k b U R)
    (hf : ∀ l ∉ S, Floor G x l)
    (hx : Run G x u a) (hy : Run G c v y)
    (hu : u.length ≤ endFactor b) (hw : v.length ≤ endFactor b)
    (ha : ∀ l ∈ S, depthFactor b ≤ a.stock l)
    (hc : ∀ l ∈ S, depthFactor b ≤ c.stock l)
    (hd : Dyadic.reserve k (4*U) ≤ depthFactor b)
    (hm : 2^m ≤ 2*(total C n + 1)) :
    Dyadic.Funded G a c Finset.univ i k (4*U) m := by
  intro l _
  by_cases hl : l ∈ S
  · refine .inr ⟨hd.trans (le_min (ha l hl) (hc l hl)),fun hg hi => ?_⟩
    have h₁ := (effect_bound hx.walk.subset l k (fun _ h => hv _ h _)).trans
      (Nat.mul_le_mul_right _ hu)
    have h₂ := (effect_bound hy.walk.subset l k (fun _ h => hv _ h _)).trans
      (Nat.mul_le_mul_right _ hw)
    have h₃ := hx.effect_eq l
    have h₄ := hy.effect_eq l
    exact budget (he.2 _ hg hi) (by omega) (by omega) hm
  exact .inl ((hf _ hl).next hx)

theorem connect (hk : 0 < k) (hl : G.length ≤ k) (hv : BoundUpdates G k)
    (hC : Catalogue G C) (hs : single C ≤ k)
    (ht : Carrier G x.pc i C T k) (hp : Walk G x.pc W y.pc) (hp' : W.length ≤ k)
    (hd : Dyadic.reserve k (4*U) ≤ depthFactor b) (hn : Balance C W x y n)
    (he : Eligible G x.stock y.stock i C n k b U R) (hb : Linear.Bounded (portLimit R) n)
    (hf : ∀ l ∉ S, Floor G x l)
    (hx : Run G x u a) (hy : Run G c v y) (ha' : a.pc = x.pc) (hc' : c.pc = y.pc)
    (hu : u.length ≤ endFactor b) (hw : v.length ≤ endFactor b)
    (ha : ∀ l ∈ S, depthFactor b ≤ a.stock l)
    (hc : ∀ l ∈ S, depthFactor b ≤ c.stock l) :
    ∃ w, Run G x w y := by
  obtain ⟨m,hm,hm₁,hm₂⟩ := bits hb hs
  have hh := transfer hv he hf hx hy hu hw ha hc hd hm₂
  let N := Dyadic.count (Dyadic.grain k (4*U)) m
  have h₁ : Walk G x.pc u x.pc := by simpa only [ha'] using hx.walk
  have h₂ : Walk G y.pc v y.pc := by simpa only [hc'] using hy.walk
  have h₃ : u.length+v.length+N*T.length ≤ (R+1)*rate k b U :=
    (Nat.add_le_add (by omega : u.length+v.length ≤ 2*endFactor b)
      (Nat.mul_le_mul_left N ht.length)).trans (tours hm)
  obtain ⟨r,hr,hr'⟩ := charge hC h₁ h₂ ht.tour.1 N (fun z => h₃.trans (he.1 z))
  have h₄ : total C r ≤ 2^m := le_trans
    (Finset.sum_le_sum fun z _ => Nat.mul_le_mul_right (C z).length (hr z)) hm₁
  have h₅ (l) : (c.stock l : ℤ) = a.stock l + (N : ℤ)*effect T l + volume C r l + effect W l := by
    have hbal := hn l
    rw [hr'] at hbal
    rw [hx.effect_eq]
    have := hy.effect_eq l
    omega
  obtain ⟨w,hw,hs',he',_⟩ := Dyadic.log_traversal G a c Finset.univ i T W C r k (4*U) m
    hk hl hv (by rw [ha'];exact ht) (by rw [ha',hc'];exact hp) hp' hC.simple hs h₄ hh h₅
  exact ⟨_,(hx.append (Line.run_of hw he' hs')).append hy⟩

end VASS.Ordinary.Raw.Logarithmic
