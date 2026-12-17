import Statements.LongWord
import Statements.ShareBits
import Statements.VisitBudget

/-! SP Lemma 1 and HR §2. Both real and formal permissions have
a cone of permitted transactions, a deposit, and a quantitative
limit on transactions that change older tests. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P : ℕ}

/-- The budget rows of WA (6.1) evaluated on an allowance. -/
noncomputable def fees (I : Letter d P) (i : Fee d P) : Allowance d →ₗ[ℝ] ℝ :=
  let m : Fin d → Allowance d →ₗ[ℝ] ℝ := fun j =>
    (LinearMap.proj j).comp (LinearMap.fst ℝ _ _)
  let v : Fin d → Allowance d →ₗ[ℝ] ℝ := fun j =>
    (LinearMap.proj j).comp (LinearMap.snd ℝ _ _)
  Sum.elim (fun a => ∑ j, (row I a j : ℝ) • m j)
    (Sum.elim (fun j => v j + m j) (fun j => v j - m j)) i

structure Reservation (d : ℕ) where
  width : ℕ
  cone : Letter d width
  older : Finset (Fin d)
  deposit : List (Stock d)
  credit : ℝ
  share : ℝ
  limit : ℝ

namespace Reservation

def Sized (B : Reservation d) (L : ℕ) :=
  B.width ≤ L+1 ∧ 1 ≤ (L+1 : ℝ)*B.share ∧ 1 ≤ (L+1 : ℝ)*B.limit

def Includes (B : Reservation d) (G : List (Arc d)) (A : Chunk d) (a b : ℕ) :=
  ∀ k, a ≤ k → k ≤ b → ∀ v, OfferedAt G A k v → B.cone.admits v

structure Ready (B : Reservation d) (G : List (Arc d)) (A : Chunk d)
    (V : Space d) (T : Finset (Fin d)) (x : Stock d) (a b : ℕ) (m : List (Stock d))
    (L : ℕ) : Prop where
  size : B.Sized L
  cover : B.Includes G A a b
  funds : B.cone.admits B.deposit.sum
  grant : Share V B.older T (fees B.cone) x (allowance m) (allowance B.deposit)
    B.credit B.share B.limit

/-- The returned list has a balanced physical account with the
outside pool. The exchange pairs are separated into free and
limited pairs. -/
def Settles (B : Reservation d) (V : Space d) (T : Finset (Fin d)) (m t : List (Stock d)) :=
  ∃ f g u v, Receipt V B.older T m t f g u v ∧ Budget B.cone B.deposit (f++u) ∧
    (∀ z ∈ g++v, B.cone.admits z) ∧
    travel Finset.univ u + travel Finset.univ v ≤ B.limit * B.credit

def openPool (T : Finset (Fin d)) (m : List (Stock d)) : Reservation d :=
  ⟨1,Finset.univ,T,m,0,1,1⟩

end Reservation

def FormalShare : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (A : Chunk d) (V : Space d) (T : Finset (Fin d))
    (x : Stock d) (a b L : ℕ) (m : List (Stock d)),
    let B := Reservation.openPool T m
    B.Ready G A V T x a b m L ∧
      (Supported T V → ∀ t, B.Settles V T m t ↔ Preserves m t)

end VASS.Ordinary.Raw.Terminal.Redemption
