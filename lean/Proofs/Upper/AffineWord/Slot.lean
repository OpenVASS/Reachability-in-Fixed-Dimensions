import Statements.AffineWord
import Proofs.Upper.AffineReply.Theorem

/-! At a short original slot one failed test produces the
whole-word hypothesis. The bound for the letters or visit count
uses the old graph and its update bound only. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

variable {U E n' : ℕ} {J : Finset (Fin d)}

theorem slot_reduce (g : ℕ) :
    ∃ k, ∀ w, ∃ f, ∀ {Q : Range} {c d r L n a b : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)) (R : ℕ → ℕ),
    3 ≤ r → WordAt Q r c w g → Scene G A H L → d ≤ n → n ≤ L → G.length ≤ n → BoundUpdates G n →
    let V := silentSpace H A.waiting
    (∀ p, p < rankOn H A.waiting → Q r p V T) →
    OnSlot G A a b → OfferedList G A a b m → Ledger.Paid T x m → Monotone R →
    Choice G A T x a b m c (r-1) (fun B => price f (L+B)) R (elementary k n) 1 := by
  obtain ⟨u,hu⟩ := strip_cells
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨k,hk⟩ := (((e.add (e.elementary u)).elementary g).add (.const 1))
  refine ⟨k,?_⟩
  intro w
  obtain ⟨f,hf,hcost⟩ := slot_size w u
  refine ⟨f,?_⟩
  intro Q c d r L n a b G A H T x m R hr hw sc hd hn hl hv V hd' hslot ho hp hR p q z hlen
  let D := n + elementary u n
  have hK : elementary g D + 1 ≤ elementary k n := hk n
  obtain ⟨i,hi,hlen⟩ := Piece.bisect hK hlen
  by_cases hit : AllRaised G A (R i) b
  · have hcap := (hcost d L 0 (R p) 0 sc.dim (Nat.zero_le _) (Nat.zero_le _)).1
    have hm : 1 ≤ price f (L+R p) :=
      (show 1 ≤ L+R p+f by omega).trans (selectionCost.ge ..)
    refine ⟨p,i,hi,?_⟩
    rw [one_mul]
    exact Plan.single (Piece.success sc.length sc.updates hslot ho hp hit hcap hm) (by omega) hm
  unfold AllRaised at hit
  push Not at hit
  obtain ⟨j,hj,hj'⟩ := hit
  obtain ⟨B,K,C,o,_,hsize,hpool⟩ := hu G A H j hd hl hv sc.space sc.active
    hslot (Unraised.mem.mpr ⟨hj,hj'⟩)
  let Z := L+K.length+elementary u L
  let U := silentSpace H {j}
  have sc' := sc.store o (by unfold Z;omega : L ≤ Z) (by unfold Z;omega)
  have hc' := o.count.ge
  have ho' := (o.lists hc').mp ho
  have hh' : Q r (rankOn U C.waiting) (silentSpace U C.waiting) T := by
    rw [o.silent]
    exact hd' _ (by have := o.projected;unfold U;omega)
  have hh : ∃ P k, P ≤ Z ∧ k ≤ Z+1 ∧ (P ≤ D ∨ k ≤ D) ∧ Pooled K C a b P k := by
    rcases hpool with h|h
    · exact ⟨n,_,by unfold Z;omega,by unfold Z;omega,.inl (Nat.le_add_right ..),h⟩
    have := elementary_mono u hn
    exact ⟨n+K.length,_,by unfold Z;omega,by unfold Z;omega,.inr (Nat.le_add_left ..),h⟩
  obtain ⟨P,k,hP,hk',halt,hpo⟩ := hh
  obtain ⟨i',j',⟨h₁,h₂,h₃⟩,ans⟩ := hw K C U T x m R sc' hh'
    (hd.trans (Nat.le_add_right n (elementary u n))) hP hk' halt hpo ho' hp hR i q z hlen
  have hs' := hsize.trans (Nat.mul_le_mul_left _ (elementary_mono u hn))
  have hm := (hcost d L (R i) (R i') K.length sc.dim (hR h₁) hs').2
  refine ⟨i',j',⟨((Nat.le_add_right ..).trans hi.2.2).trans h₁,h₂,h₃⟩,?_⟩
  rw [one_mul]
  exact (ans.lift o.toOfferStore hc').relax le_rfl hm hm le_rfl

theorem WordRule.slot (hw : WordRule c w g) :
    ∃ f k, ∀ {d r L n a b : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)) (R : ℕ → ℕ),
    4 ≤ r → Scene G A H L → d ≤ n → n ≤ L → G.length ≤ n → BoundUpdates G n →
    let V := silentSpace H A.waiting
    Supported T V → rankOn H A.waiting + dimension V ≤ 2*r+1 →
    OnSlot G A a b → OfferedList G A a b m → Ledger.Paid T x m → Monotone R →
    Choice G A T x a b m c (r-1) (fun B => price f (L+B)) R (elementary k n) 1 := by
  obtain ⟨k,hk⟩ := slot_reduce g
  obtain ⟨f,hf⟩ := hk w
  refine ⟨f,k,?_⟩
  intro d r L n a b G A H T x m R hr sc hd hn hl hv V hs hsum
  exact hf G A H T x m R (by omega) (hw r hr) sc hd hn hl hv
    (fun p h => ⟨hs,by unfold V at hsum;omega⟩)

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
