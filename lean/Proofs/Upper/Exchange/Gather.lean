import Proofs.Upper.Exchange.Options

namespace VASS.Ordinary.Raw.Reward.Layers

open Finset
variable {n m k p q a b t L M N : ℕ} {d g : ℕ → ℤ} {h u v : Trace}
    {x y : Bool} {f : ℕ → ℕ}
variable {I : Type} {s t : Finset I} {P Q : Packet} {A B : I → Packet}
variable {S : Key → Packet} {a₀ b₀ : Key → ℕ}

def part (a b : Key → ℕ) : Pick → Key → ℕ
  | .old => 0
  | .high => a
  | .low => b

def save (P : Packet) (c : Pick) := if c = .old then P else 0

def put (P : Packet) (S : Key → Packet) (a b : Key → ℕ) (c : Pick) :=
  save P c + mix S (part a b c)

theorem Offers.coincide (hh : Offers n L d g P S a₀ b₀) (c : Pick) :
    Coincide n d (put P S a₀ b₀ c) P := by
  cases c
  · simp [Coincide,put,save,part]
  · simpa [put,save,part] using hh.top
  · simpa [put,save,part] using hh.low

theorem Offers.mass (hh : Offers n L d g P S a₀ b₀) (c : Pick) :
    ∑ k, part a₀ b₀ c k ≤ load P := by
  cases c
  · simp [part]
  · exact hh.left
  · exact hh.right

theorem read_put (P : Packet) (S : Key → Packet) (a b : Key → ℕ) (c : Pick) :
    score g (put P S a b c).2.2 n =
    Pick.read (score g P.2.2 n) (score g (mix S a).2.2 n) (score g (mix S b).2.2 n) c := by
  cases c <;> simp [put,save,part,Pick.read]

theorem gather (s : Finset I) (A : I → Packet) (S : Key → Packet)
    (a b : I → Key → ℕ) (f : I → Pick) :
    (∑ i ∈ s, put (A i) S (a i) (b i) (f i)) =
    (∑ i ∈ s.filter (fun i => f i = .old), A i) +
    mix S (fun k => ∑ i ∈ s, part (a i) (b i) (f i) k) := by
  simp only [put,save,mix,sum_add_distrib]
  rw [sum_filter]
  congr 1
  rw [sum_comm]
  simp [sum_smul]

end VASS.Ordinary.Raw.Reward.Layers
