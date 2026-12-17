import Proofs.Upper.WholeDeletion.Length

namespace VASS.Ordinary.Travel.Pricing.Shorten.Packing

variable {d k l L B C H M : ℕ} {I J K : Type} [DecidableEq K]
  {Q : K → Query d J} {A : K → I → Arc d → ℤ}
  {e y : K → Holding d} {w : List (Arc d)}

variable {u v : List (Var d K J)} {s : K × J} {a c : K}
  {n f p : Inventory d K (Var d K J)}

def extended (Q : K → Query d J) (A : K → I → Arc d → ℤ) (a : K) :
    I ⊕ (K × J) → Arc d → ℤ
  | .inl i => A a i
  | .inr (c,j) => if c = a then (Q a).test j else fun _ => 0

def slot (Q : K → Query d J) (A : K → I → Arc d → ℤ) (a : K) :
    Slot d (I ⊕ (K × J)) :=
  ⟨(Q a).graph,(Q a).guard,(Q a).base,extended Q A a⟩

theorem limited (hq : ∀ a, (Q a).Ready L) (ha : ∀ a, Limited (Q a).graph (A a) L)
    (a : K) : Limited (Q a).graph (extended Q A a) L := by
  rintro (i|⟨c,j⟩) x h
  · exact ha _ _ x h
  · rw [extended]
    split
    · exact (hq a).tests _ _ h
    · exact Nat.zero_le _

theorem bounded (hq : ∀ a, (Q a).Ready L) (ha : ∀ a, Limited (Q a).graph (A a) L)
    (hk : ∀ a, (Q a).guard.card ≤ k) (a : K) :
    (slot Q A a).Bounded k ((B+1)*L) := by
  have h := Nat.le_mul_of_pos_left L (Nat.succ_pos B)
  exact ⟨hk a,(hq a).edges.trans h,fun _ e i => ((hq a).updates _ e i).trans h,
    fun _ _ e => (limited hq ha a _ _ e).trans h⟩

variable [DecidableEq J]

def unit (s : K × J) : I ⊕ K × J → ℤ
  | .inl _ => 0
  | .inr t => if s = t then 1 else 0

def column (Q : K → Query d J) (A : K → I → Arc d → ℤ) (i : I ⊕ K × J) :
    Var d K J → ℤ
  | .inl (a,w) => reading (extended Q A a i) w
  | .inr s => -unit s i

def adjustment (u : List (Var d K J)) : I ⊕ K × J → ℤ
  | .inl _ => 0
  | .inr s => slack s u

theorem adjustment_left (u : List (Var d K J)) (a : K) (w : List (Arc d))
    (i : I ⊕ K × J) :
    adjustment (.inl (a,w) :: u) i = adjustment u i := by
  cases i <;> simp [adjustment]

theorem adjustment_right (u : List (Var d K J)) (s : K × J) (i : I ⊕ K × J) :
    adjustment (.inr s :: u) i = adjustment u i + unit s i := by
  rcases i with i|t
  · simp [adjustment,unit]
  · by_cases h : s = t <;> simp [adjustment,unit,slack,forTest,h]

theorem column_bound (hl : 1 ≤ L) (hq : ∀ a, (Q a).Ready L)
    (ha : ∀ a, Limited (Q a).graph (A a) L)
    (hg : ∀ a w, .inl (a,w) ∈ u → w ⊆ (Q a).graph ∧ w.length ≤ B)
    (i : I ⊕ K × J) (x : Var d K J) (hx : x ∈ u) :
    (column Q A i x).natAbs ≤ (B+1)*L := by
  rcases x with ⟨a,w⟩|s
  · obtain ⟨hs,he⟩ := hg _ _ hx
    exact (reading_bound hs (limited hq ha a) i).trans
      (Nat.mul_le_mul_right _ (he.trans (Nat.le_succ _)))
  have hp := hl.trans (Nat.le_mul_of_pos_left L (Nat.succ_pos B))
  refine le_trans ?_ hp
  rcases i with i|t
  · simp [column,unit]
  · by_cases h : s = t <;> simp [column,unit,h]

end VASS.Ordinary.Travel.Pricing.Shorten.Packing
