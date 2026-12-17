import Statements.PendingShares

/-! PA §2. Two lists of permitted sites can be merged in cut
order. Every prefix is covered by a prefix of each list, even
when several sites use the same cut. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

def MergePeaks : Prop :=
  ∀ {d M h a b : ℕ} (G : List (Arc d)) (A : Chunk d)
    (us vs : List (Site d)) (β : ℝ),
    AtPeaks G A M h a b us → AtPeaks G A M h a b vs → 0 ≤ β →
    let p := scaled β (us.map Site.move)
    let q := vs.map Site.move
    ∃ ws, AtPeaks G A M h a b ws ∧ ws.length = us.length + vs.length ∧
      (ws.map Site.move).Perm (p++q) ∧
      ∀ (T : Finset (Fin d)) (x y : Stock d), Ledger.Paid T x p → Ledger.Paid T y q →
        Ledger.Paid T (x+y) (ws.map Site.move)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
