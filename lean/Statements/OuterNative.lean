import Statements.OuterMiddle

/-! An original interval may enter without a prescribed level.
Use the old graph bound to count its component route before making
any price-dependent stores. Keep the new visits unsplit. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Linear.Grouping

namespace Outer

variable {d : ℕ}

def NativeReady (r K : ℕ) : Chain d → Prop
  | .visit Z => Used Z K ∧ cycleRank Z.graph ≤ r
  | .bridge a b => ∀ i, ((b i : ℤ) - a i).natAbs ≤ K
  | .join s t => s.last = t.first ∧ NativeReady r K s ∧ NativeReady r K t

structure NativeReplacement (G : List (Arc d)) (x y : Config d) (r K n : ℕ)
    (s : Chain d) : Prop where
  ready : NativeReady r K s
  represents : s.Represents G x y
  leaves : s.size ≤ n
  high : above r s ≤ n

end Outer

def OuterNative : Prop :=
  ∃ a, ∀ {d L P U r : ℕ} (F : Journey d) (H : Space d) (J : Finset (Fin d)),
    d ≤ L → Used F L → F.graph.length ≤ P → cycleSpace F.graph ≤ H →
    dimension H = r+1 → Responsive J H →
    let K := L + elementary a (L+U)
    (Divided F J U → ∃ s, Outer.NativeReplacement F.graph F.start F.finish r K 2 s) ∧
    ∀ (A : Middle d) (W V : Finset (Fin d)) (X Y : ℕ),
      W ⊆ J → V ⊆ J → A.Cut F W V X Y U →
      (cycleSpace A.core.graph ≠ H →
        ∃ s, Outer.NativeReplacement F.graph F.start F.finish r K 3 s) ∧
      (cycleSpace A.core.graph = H →
        (∃ l, ∃ T : Track d l, l ≤ P+1 ∧ l ≤ L+1 ∧
          T.Realizes F.graph A.first A.middle A.last H L) ∧
        ∀ {l q B M R E : ℕ} (T : Track d l) (I : Panel d l q)
          (m : Fin l → Fin q → ℕ) (g : Fin l → Row d),
          l ≤ P+1 → T.Realizes F.graph A.first A.middle A.last H B →
          I.stem.space = H → I.Reported T.history M R E m g →
          ∃ s, Outer.NativeReplacement F.graph F.start F.finish r
            (K + Outer.productCost d l M R E B) (2*(P+1)+2) s)

end VASS.Ordinary.Raw.Terminal
