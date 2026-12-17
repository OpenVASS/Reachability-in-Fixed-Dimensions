import Statements.FrameStore

/-! The first report in ST §3. If one stored row does not give a
positive space, an active coordinate can be stored as well. The
whole route remains a single object in both cases. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d l r n b s p q L M E B D X N : ℕ} {G w u v : List (Arc d)}
  {F Z W : Journey d} {f : Row d} {J : Finset (Fin d)} {H : Space d}


def FrameDrop : Prop :=
  ∃ a, ∀ {d : ℕ} (F : Journey d) (H : Space d) (f : Row d) (L B : ℕ),
    d ≤ L → Framed F H L → Positive H → Active H f → PriceBound f B →
    CycleNonnegative F.graph f → Store.InBox F.graph f B F.start F.word →
    ∃ Z K, Refines Z F ∧ Framed Z K (elementary a (L+B)) ∧ K ≤ H ∧
      ((dimension K + 1 = dimension H ∧ Positive K ∧ LocalBound Z L) ∨
       dimension K + 2 = dimension H)

end VASS.Ordinary.Raw.Terminal
