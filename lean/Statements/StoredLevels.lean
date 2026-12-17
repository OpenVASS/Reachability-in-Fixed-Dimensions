import Statements.StoredChunk

/-! Simultaneous storage on a prescribed level. The new homogeneous
bound depends only on the original small space and the dimension,
not on the numerical value of the stored counters. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {I : Finset (Fin d)} {i : Fin d} {M' a b T P : ℕ}
  {Y : Site d} {t : List (Site d)} {β : Stock d} {m₀ : List (Stock d)}
variable {C : Chunk d} {Q : List (Arc d)}

def StoredLevels : Prop :=
  ∃ c, ∀ {d : ℕ} (H : Space d) (D : Finset (Fin d)) (L E B : ℕ),
    d ≤ L → SmallSpace H L →
    SmallSpace (silentSpace H D) (elementary c L) ∧
    ∀ x : Stocking d, Level H E x → (∀ i ∈ D, x i ≤ B) →
      Level (silentSpace H D) (elementary c (L+E+B)) x

def StoredAlong : Prop :=
  ∃ c, ∀ {d : ℕ} (G K : List (Arc d)) (H : Space d) (D : Finset (Fin d))
      (A C : Chunk d) (f : ℕ → ℕ) (L s h U : ℕ),
    d ≤ L → SmallSpace H L → StoredChunk G K f D A C →
    A.Good G s h U → D ⊆ A.after →
    (∀ u v z, A.word = u ++ v → Run G A.start u z → Level H (L+L*L) z.stock) →
    SmallSpace (silentSpace H D) (elementary c L) ∧
    ∀ u v z, C.word = u ++ v → Run K C.start u z →
      Level (silentSpace H D) (elementary c (L+s)) z.stock

end VASS.Ordinary.Raw.Terminal
