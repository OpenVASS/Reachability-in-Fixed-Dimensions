import Proofs.Upper.GroupProduct.Levels

namespace VASS.Ordinary.Journey
open Linear Linear.Ordered Linear.Grouping

variable {d M E B Q : ℕ} {W : Journey d} {f : Row d} {H K : Space d}
    {G G' w : List (Arc d)} {p : ℕ}
variable {r : Representatives d} {T : Stock d → ℤ → Stock d} {N : ℕ} {u : Row d}

def Exact (H : Space d) (u : Row d) (T : Stock d → ℤ → Stock d) :=
  ∀ a z x, x - T a z ∈ wall H u ↔ x-a ∈ H ∧ evaluate u x = z

theorem Exact.transport (ht : Exact H u T) (a b : Stock d) (e : Row d) (z : ℤ)
    (h : Transmit H a b e) : Transmit (wall H u) (T a z) (T b (z + pairing u e)) e := by
  have ha := (ht a z (T a z)).mp (by rw [sub_self];exact (wall H u).zero_mem)
  refine (ht _ _ _).mpr ⟨?_,?_⟩
  · convert H.add_mem ha.1 h using 1
    abel
  · rw [evaluate_add,ha.2,evaluate_lift,Int.cast_add];rfl

theorem Exact.levels (ht : Exact H u T)
    (hs : ∀ E Q r z, Within r E → z.natAbs ≤ Q →
      Within (T r z) (representativeSize d M N E Q))
    (h : Levels G H r E) (Q : ℕ) :
    Levels (Store.product G u Q) (wall H u) (productLevel T Q r)
      (representativeSize d M N E Q) := by
  refine ⟨fun p => hs E Q _ _ (h.bounded _) (Store.value_bound Q p),?_⟩
  intro a ha
  obtain ⟨he,hv⟩ := Store.edge_facts ha
  unfold productLevel
  rw [hv]
  exact ht.transport _ _ _ _ (h.edges _ he)

theorem Exact.lift (ht : Exact H u T) {x : Config d}
    (hx : liftMark x.stock - r x.pc ∈ H) (hb : (read u x.stock).natAbs ≤ Q) :
    liftMark x.stock - productLevel T Q r (Store.liftConfig u Q x).pc ∈ wall H u := by
  simp only [productLevel,Store.liftConfig,Store.control_pack _ hb,Store.value_pack _ hb]
  exact (ht _ _ _).mpr ⟨hx,price_mark _ _⟩

end VASS.Ordinary.Journey
