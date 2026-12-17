import Proofs.Upper.VisitRule.Sheet

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

open Bounds

def scale (a r L : ℕ) := L + elementary a L + elementary r L + L*(2*L+1)

theorem allowance (a r : ℕ) : ∃ c, ∀ L,
    norm (scale a r L) ≤ elementary c L ∧ L*(2*scale a r L+1) ≤ elementary c L := by
  have hx := elementary_start (id : ℕ → ℕ)
  have hs : Within (elementaryFamily id) (scale a r) :=
    ((hx.add (hx.elementary a)).add (hx.elementary r)).add
      (hx.mul (((Within.const 2).mul hx).add (.const 1)))
  have hd := ((Within.const 6).mul hs).mul hs
  have he := hs.add (hd.mul hs)
  have hk := ((Within.const 2).mul he).add hs
  have hm := (hk.add (he.mul hs)).add hd
  have hn : Within (elementaryFamily id) (fun L => norm (scale a r L)) :=
    (((hs.add (hs.mul hs)).add (((Within.const 2).mul hs).mul hs)).add hm).add
      ((hk.add hs).add hs)
  exact hn.pair (hx.mul (((Within.const 2).mul hs).add (.const 1)))

theorem capacity_le (hl : G.length ≤ L) (hb : L*(2*b+1) ≤ B) (T : ℕ) :
    G.length * Store.width ((T+1)*b) ≤ (T+1)*B := by
  refine (Nat.mul_le_mul_right _ hl).trans ?_
  unfold Store.width
  have he : 2*((T+1)*b)+1 ≤ (T+1)*(2*b+1) := by
    rw [mul_left_comm 2 (T+1),mul_add,mul_one]
    omega
  exact (Nat.mul_le_mul_left _ he).trans (by
    rw [mul_left_comm];exact Nat.mul_le_mul_left _ hb)

theorem lower (hw : Run J.graph J.start J.word J.finish) (hl : J.graph.length ≤ L)
    (hv : BoundUpdates J.graph L) (hQ : Q ≤ b) (hb : L*(2*b+1) ≤ B)
    (ha : ∃ c, SimpleCycle J.graph c ∧ cost f c ≠ 0)
    (he : ∀ u v, J.word = u ++ v → (cost f u).natAbs ≤ (T+1)*Q) :
    ∃ K, Reduced J K L ((T+1)*B) :=
  reduce hw hv (capacity_le hl hb T) ha
    (fun u v h => (he u v h).trans (Nat.mul_le_mul_left _ hQ))

end VASS.Ordinary.Raw
