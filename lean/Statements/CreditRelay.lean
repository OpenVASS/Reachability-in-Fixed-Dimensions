import Statements.LoanRelay

/-! An advance from a later word can cover many intervening cuts.
Only a deficit on retained coordinates requires a later peak.
The amount needed at a cut can vary with the coordinate. -/

namespace VASS.Linear.Ledger

open Ordered Selection

def Repaid {d : ℕ} (T R : Finset (Fin d)) (E : ℕ) (α : ℝ)
    (x : Stock d) (v : List (Stock d)) (i : Fin d) (a : ℝ) :=
  a + (α • lending T R x) i ≤ 0 ∨
    (i ∈ R ∧ ∃ u, u <+: v ∧ E * (E*a + α*mass R x) ≤ α * (x i + u.sum i))

def CreditRelay : Prop :=
  ∃ c, ∀ d n M : ℕ,
    let E := Ordinary.elementary c (d+n+M)
    2 ≤ E ∧ ∀ {X I : Type} (f : X → I) (S : Finset I) (C : I → Stock d → Prop)
      (T R : Finset (Fin d)) (cs ds : List X) (a : X) (x y z : Stock d)
      (p q w m v : List (Stock d)) (α : ℝ),
      let h := x+(p++w++m++[y]).sum
      let b := α • lending T R h
      R ⊆ T → SmallColumns C M → cs.length ≤ n → Greedy.Uses f S cs →
      Greedy.Complete f S T.card ds → Assigned f C cs v → Paid T h v →
      0 ≤ α → α ≤ 1 → Preserves p (q++[z]) → Paid T x q →
      Assigned f C ds w → Conic (C (f a)) y → Conic (C (f a)) z →
      (∀ u, u <+: w → ∀ i ∈ T, z i + b i ≤ (x+p.sum) i + u.sum i) →
      (∀ u, u <+: m → ∀ i ∈ T, Repaid T R E α h v i (z i - ((x+(p++w).sum) i + u.sum i))) →
      ∃ r t w', Advance f C T b h cs ds v r t ∧ Together w r w' ∧
        Assigned f C ds w' ∧ Conic (C (f a)) (y+z) ∧
        Paid T x (q++w'++m++[y+z]++t) ∧
        Preserves (p++w++m++[y]++v) (q++w'++m++[y+z]++t)

/-- A common pool can receive an entire list of deferred movements.
The required margin on the way to the pool is their net sum. Inside
the pool we use a bound on their total positive part. -/
def PoolCredit : Prop :=
  ∃ c, ∀ d n M : ℕ,
    let E := Ordinary.elementary c (d+n+M)
    2 ≤ E ∧ ∀ {X I : Type} (f : X → I) (S U : Finset I) (C : I → Stock d → Prop)
      (T R : Finset (Fin d)) (cs ds es fs : List X) (x z : Stock d)
      (p q e w m y v : List (Stock d)) (α : ℝ),
      let h := x+(p++w++m++y).sum
      let b := α • lending T R h
      R ⊆ T → SmallColumns C M → cs.length ≤ n → Greedy.Uses f S cs →
      Greedy.Complete f S T.card ds → Assigned f C cs v → Paid T h v →
      0 ≤ α → α ≤ 1 → Preserves p (q++e) → Paid T x q →
      Assigned f C ds w → Assigned f C es e → Assigned f C fs y →
      Greedy.Uses f U es → Greedy.Full f U fs →
      (∀ i ∈ T, expense e i + e.sum i ≤ 2*z i) →
      (∀ u, u <+: w → ∀ i ∈ T, e.sum i + b i ≤ (x+p.sum) i + u.sum i) →
      (∀ u, u <+: m → ∀ i ∈ T, Repaid T R E α h v i (e.sum i - ((x+(p++w).sum) i + u.sum i))) →
      (∀ u, u <+: y → ∀ i ∈ T, Repaid T R E α h v i (z i - ((x+(p++w++m).sum) i + u.sum i))) →
      ∃ r t w' y', Advance f C T b h cs ds v r t ∧ Together w r w' ∧
        Assigned f C ds w' ∧ Assigned f C fs y' ∧ Preserves (e++y) y' ∧
        Paid T x (q++w'++m++y'++t) ∧
        Preserves (p++w++m++y++v) (q++w'++m++y'++t)

end VASS.Linear.Ledger
