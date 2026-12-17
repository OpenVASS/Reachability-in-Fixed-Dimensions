import Statements.SignedSubstitutes
import Proofs.Upper.SignedJob.Theorem
import Proofs.Upper.FLOptions.Size
import Proofs.Upper.WeakBlocks.Split

/-! Bound the total number of inventory loops by the old
length times the number and size of the charge rows. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Timeline Retain Matrix
open Linear.Grouping

variable {d n P D a b L h k B M : ℕ} {S : Positions d n P} {T R O U : Finset (Fin d)}
    {V : Space d} {G : List (Arc d)} {A : Chunk d} {I : Letter d P}
    {x y z : Stock d} {p q : List (Stock d)} {α β δ ε s : ℝ} {i : Fin d} {l : Fin n}
    {K H : Type} [Fintype K] [Fintype H]
    {t : K → Fin n} {w : K → List (Arc d)} {μ ν : K → ℝ}
    {e : K → Timeline.Step n (Fin d) (Charges d P)}
    {f : Fin n → Stock d} {u : List (Arc d)} {Q : Quote (Fin d) (Charges d P)}
open Travel.Pricing
variable {C : Pricing.Query (d+1) (Tests d P)} {r : ℕ} {y₀ : List (Arc (d+1))}

theorem loops_length {J : Type} [Fintype J] (c : J → ℕ)
    (hc : ∀ j, c j ≤ B) (d p : ℕ) :
    (Inventory.loops d p c).length ≤ Fintype.card J * B := by
  rw [Inventory.loops,List.length_flatMap]
  simp only [List.length_replicate]
  have h := List.sum_le_card_nsmul ((Finset.univ : Finset J).toList.map c) B (by
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact hc j)
  simpa using h

theorem encoded_length {J H : Type} [Fintype H] {F : Query d J} {E : H → Arc d → ℤ}
    (hu : F.word ⊆ F.graph) (he : Pricing.Limited F.graph E L)
    (hc : Fintype.card H ≤ L) :
    (Inventory.encode F E).word.length ≤ overhead L * F.word.length := by
  have hb (j : H) : (reading (E j) F.word).toNat ≤ L*F.word.length := by
    have h := Pricing.reading_bound hu he j
    rw [Nat.mul_comm]
    omega
  simp only [Inventory.encode,List.length_append,List.length_map,overhead,add_mul,one_mul]
  apply Nat.add_le_add_left
  exact (loops_length _ hb _ _).trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hc)

theorem charged_length (hg : BoundUpdates S.graph D) (hG : G ⊆ S.graph)
    (hu : (FL.short S G).accepts l u) :
    (FL.charged S G l u).word.length ≤ overhead (FL.querySize d P D) * u.length := by
  have h₁ : Fintype.card (Fee d P) ≤ FL.querySize d P D := by unfold FL.querySize;omega
  have h₂ : pricedSize d P D ≤ FL.querySize d P D := by unfold FL.querySize;omega
  apply encoded_length (F := (FL.short S G).query l u)
    (E := feeMap S.letter (S.old l)) hu.1.trace.subset _ h₁
  intro j e he
  exact (feeMap_limited (G := G) (L := D) (fun a ha => hg a (hG ha))
    S.letter (S.old l) j e he).trans h₂

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
