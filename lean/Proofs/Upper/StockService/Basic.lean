import Statements.StockService
import Proofs.Upper.FailedSelection.Lists
import Proofs.Upper.OmitTests.Theorem
import Proofs.Upper.PlanarScan.Range

/-! An omitted test is restored after any replacement with the prescribed
variation bound. Concatenation uses the old total at the interface. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d L M N h F P B U k a b c i j p q : ℕ} {J T D W : Finset (Fin d)} {H : Space d}
  {G : List (Arc d)} {C : Chunk d} {u v m : List (Stock d)} {x y : Stock d}

namespace Service

theorem relax {M' h' N' : ℕ} (hs : Service G C T x a b M h N m)
    (hM : M ≤ M') (hh : h' ≤ h) (hN : N ≤ N') : Service G C T x a b M' h' N' m := by
  obtain ⟨t,ht,hn,he,hp⟩ := hs
  exact ⟨t,ht.relax hM hh,hn.trans hN,he,hp⟩

theorem mono (hs : Service G C T x a b M h N m) (ha : i ≤ a) (hb : b ≤ j) :
    Service G C T x i j M h N m := by
  obtain ⟨t,ht,hn,he,hp⟩ := hs
  exact ⟨t,ht.sub ha hb,hn,he,hp⟩

theorem append {N' : ℕ} (hs : Service G C T x a b M h N u)
    (ht : Service G C T (x+u.sum) b c M h N' v) :
    Service G C T x a c M h (N+N') (u++v) := by
  obtain ⟨l,hl,hn,he,hp⟩ := hs
  obtain ⟨r,hr,hn',he',hp'⟩ := ht
  refine ⟨l++r,hl.append hr,by rw [List.length_append]; exact Nat.add_le_add hn hn',?_⟩
  rw [List.map_append]
  exact ⟨he.append he',hp.append (by rw [he.1]; exact hp')⟩

theorem restore (hs : Service G C D x a b M h N m)
    (he : Ledger.FreeOrder (T \ D) x m) : Service G C T x a b M h N m := by
  obtain ⟨t,ht,hn,hp,hx⟩ := hs
  exact ⟨t,ht,hn,hp,Ledger.omit_tests.2.1 _ _ _ _ _ he hp hx⟩

theorem nil (hab : a ≤ b) (hx : ∀ i ∈ T, 0 ≤ x i) :
    Service G C T x a b M h N [] := by
  refine ⟨[],.nil hab,Nat.zero_le _,Ledger.Preserves.refl _,?_⟩
  intro u hu i hi
  obtain rfl := List.eq_nil_of_prefix_nil hu
  simpa using hx i hi

end Service

end VASS.Ordinary.Raw.Terminal.Outer
