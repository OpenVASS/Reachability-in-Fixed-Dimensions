import Proofs.Upper.Mixed.Filter

/-! Equal opposite changes at a chosen control. The bounds are
independent of markings and of any store installed later. -/

namespace VASS.Ordinary.Raw.Exchange

open Plane Store
variable {d p q r b t L M N T B Q K n m : ℕ} {G H W R w u v c : List (Arc d)}
    {x y z : Config d} {i j : Fin d} {a e : Arc d} {X Y Z : Row d}
    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

variable {A : Instance d}

def excursion (L : ℕ) := L + (2*(L*L)+1)*L + L

theorem surround (hs : A.stronglyConnected) (hp : A.control p)
    (hl : A.graph.length ≤ L) (hv : BoundUpdates A.graph L)
    (hc : SimpleCycle A.graph c) (i : Fin d) :
    ∃ w, Walk A.graph p w p ∧ w.length ≤ excursion L ∧
      (0 < effect c i → 0 < effect w i) ∧ (effect c i < 0 → effect w i < 0) := by
  obtain ⟨q,hq⟩ := hc.1
  have ht : A.control q := by
    have hn := hc.2.1
    cases hq with
    | nil => contradiction
    | cons ha _ => exact .inr (.inr ⟨_,ha,.inl rfl⟩)
  obtain ⟨u,hu,hm⟩ := (Instance.traffic hs hp ht).simple
  obtain ⟨v,hv',hn⟩ := (Instance.traffic hs ht hp).simple
  have ha := hm.trans hl
  have hb := hn.trans hl
  have h₁ := (effect_bound hu.subset i L (fun _ h => hv _ h _)).trans (Nat.mul_le_mul_right _ ha)
  have h₂ := (effect_bound hv'.subset i L (fun _ h => hv _ h _)).trans (Nat.mul_le_mul_right _ hb)
  let N := 2*(L*L)+1
  refine ⟨_,(hu.append (hq.copies N)).append hv',?_,?_⟩
  · rw [List.length_append,List.length_append,copies_length]
    exact Nat.add_le_add (Nat.add_le_add ha (Nat.mul_le_mul_left _ (hc.length_le.trans hl))) hb
  · rw [effect_append,effect_append,effect_copies]
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_left (show 1 ≤ effect c i from h) (Int.natCast_nonneg N)
      rw [mul_one] at this
      unfold N at *
      omega
    · intro h
      have := mul_le_mul_of_nonneg_left (show effect c i ≤ -1 by omega) (Int.natCast_nonneg N)
      rw [mul_neg_one] at this
      unfold N at *
      omega

def stride (L : ℕ) := excursion L * L
def radius (L : ℕ) := stride L * stride L

structure Moves (G : List (Arc d)) (p : ℕ) (i : Fin d) (N M : ℕ) : Prop where
  pos : 0 < N
  size : N ≤ M
  forward : ∃ u, Walk G p u p ∧ u.length ≤ M ∧ effect u i = N
  backward : ∃ v, Walk G p v p ∧ v.length ≤ M ∧ effect v i = -(N : ℤ)

theorem moves (hs : A.stronglyConnected) (hp : A.control p)
    (hl : A.graph.length ≤ L) (hv : BoundUpdates A.graph L)
    (hi : BothSigns A.graph i) :
    ∃ N, Moves A.graph p i N (radius L) := by
  obtain ⟨⟨c,hc,hc'⟩,⟨b,hb,hb'⟩⟩ := hi
  obtain ⟨u,hu,hm,ha,_⟩ := surround hs hp hl hv hc i
  obtain ⟨v,hv',hn,_,hd⟩ := surround hs hp hl hv hb i
  let m := (effect u i).natAbs
  let n := (effect v i).natAbs
  have he : effect u i = (m : ℤ) := by unfold m;have := ha hc';omega
  have hf : effect v i = -(n : ℤ) := by unfold n;have := hd hb';omega
  have h₁ : m ≤ stride L :=
    (effect_bound hu.subset i L (fun _ h => hv _ h _)).trans (Nat.mul_le_mul_right _ hm)
  have h₂ : n ≤ stride L :=
    (effect_bound hv'.subset i L (fun _ h => hv _ h _)).trans (Nat.mul_le_mul_right _ hn)
  have h₃ : excursion L ≤ stride L := by
    have hh := ha hc'
    have hp' : 0 < stride L := lt_of_lt_of_le (by omega : 0 < m) h₁
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hp')
  refine ⟨m*n,Nat.mul_pos (by have := ha hc';omega) (by have := hd hb';omega),
    Nat.mul_le_mul h₁ h₂,⟨_,hu.copies n,?_,?_⟩,⟨_,hv'.copies m,?_,?_⟩⟩
  · rw [copies_length];exact Nat.mul_le_mul h₂ (hm.trans h₃)
  · rw [effect_copies,he,Nat.cast_mul,mul_comm]
  · rw [copies_length];exact Nat.mul_le_mul h₁ (hn.trans h₃)
  · rw [effect_copies,hf,Nat.cast_mul,mul_neg]

end VASS.Ordinary.Raw.Exchange
