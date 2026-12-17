import Proofs.Upper.PaidAlphabet.Fragments
import Proofs.Upper.PaidVisits.Reserve
import Proofs.Upper.SupplyStock.Theorem
import Proofs.Upper.AdvanceSupport.Theorem

/-! Use the extra sections to supply all the remaining visits on success. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

variable {d L a b c k n K N M h i j p q z l t B e D r : ℕ} {G : List (Arc d)}
    {A : Chunk d} {T : Finset (Fin d)} {V : SelectionRule G A T} {x : Stock d} {μ R : ℕ → ℕ}
    {C : Visit d L} {cs ds us vs : List (Visit d L)} {Ω Ω' : Finset (Letter d L)} {I : Entrances G A L}
    {Q : Stock d → List (Visit d L) → Prop}

/-- A single request for the designated class of words. -/
def ClassQuery (V : SelectionRule G A T)
    (I : Entrances G A L) (Q : Stock d → List (Visit d L) → Prop)
    (n : ℕ) (μ R : ℕ → ℕ) (p q e : ℕ) :=
  ∀ (a b : ℕ) (x : Stock d) (cs : List (Visit d L)),
    Visits G A a b cs → cs.length ≤ n → I.allows x → Ledger.Paid T x (moves cs) →
    Q x cs → Query V x a b cs μ R p q e

abbrev OnClass {d L : ℕ} (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d))
    (I : Entrances G A L) (Q : Stock d → List (Visit d L) → Prop)
    (n : ℕ) (μ R : ℕ → ℕ) (p q e : ℕ) :=
  ClassQuery (immediate G A T) I Q n μ R p q e

/-- The suffix can be served by pooling at the original letters.
The prefix belongs to the designated class of words. -/
def SupplyFor {d L : ℕ} (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d))
    (Q : Stock d → List (Visit d L) → Prop) (a : ℕ)
    (x : Stock d) (bs us ds vs : List (Visit d L)) :=
  ∃ fs : List (Visit d L), ∃ m b, Visits G A a b fs ∧ Visits G A a b bs ∧
    fs.length = bs.length ∧ fs.map Visit.letter = bs.map Visit.letter ∧
    List.Forall₂ (fun C D => C.first = D.first ∧ C.last = D.last ∧ C.letter = D.letter) bs fs ∧
    Q x fs ∧ Assigned Visit.letter Letter.generates (us++ds++vs) m ∧
    Ledger.Paid T x (moves fs++m) ∧ Preserves (moves (bs++us++ds++vs)) (moves fs++m)

theorem use_supply {bs : List (Visit d L)}
    (hc : SelectionTest V I μ) (hr : Monotone R) (he : ClassQuery V I Q n μ R p q e)
    (hs : SupplyFor G A T Q a x bs us ds vs) (eq : us++ds = C::cs)
    (hv : Visits G A a b (bs++C::(cs++vs))) (hn : bs.length ≤ n)
    (hx : I.allows x) (ht : AllRaised G A (R q) C.last) :
    Query V x a b (bs++C::(cs++vs)) μ R p q e := by
  obtain ⟨fs,m,l,hfs,hbs,hl,_,he',easy,ha,hp,h₀⟩ := hs
  rw [eq,List.cons_append] at ha
  rw [List.append_assoc bs us ds,List.append_assoc bs (us++ds) vs,eq,List.cons_append] at h₀
  obtain ⟨c,h₁,h₂⟩ := hv.divide
  obtain ⟨rfl,_,_⟩ := h₂.bounds
  have heq := end_eq hbs h₁
  subst l
  exact Query.reserve hc hr h₁ h₂ ht ha
    (fun h => ⟨h.fixed he',(h.fixed he').source hfs⟩) hl hp h₀
    (he a _ x fs hfs (hl.le.trans hn) hx hp.first easy)

theorem ClassQuery.inside (he : ClassQuery V I Q n μ R p q e) (hi : p ≤ i) (hj : j ≤ q) :
    ClassQuery V I Q n μ R i j e :=
  fun _ _ _ _ hv hn hx hp hs => (he _ _ _ _ hv hn hx hp hs).inside hi hj

theorem supply_blocks {bs : List (Visit d L)}
    (hc : SelectionTest V I μ) (hr : Monotone R) (he : ClassQuery V I Q n μ R p q e)
    (hv : Visits G A a b ((bs++C::cs)++vs)) (hn : bs.length ≤ n)
    (hb : Greedy.Blocks Visit.letter Ω (T.card+1) (C::cs))
    (hs : ∀ us ds, C::cs = us++ds → Greedy.Complete Visit.letter Ω T.card us →
      Full Visit.letter Ω ds → SupplyFor G A T Q a x bs us ds vs)
    (hx : I.allows x) (ht : AllRaised G A (R q) C.last) :
    Query V x a b ((bs++C::cs)++vs) μ R p q e := by
  obtain ⟨us,ds,eq,hu,hd⟩ := hb.divide
  rw [List.append_assoc,List.cons_append] at hv ⊢
  exact use_supply hc hr he (hs us ds eq hu.complete hd.full) eq.symm hv hn hx ht

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
