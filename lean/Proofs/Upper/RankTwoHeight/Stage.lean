import Proofs.Upper.RankTwoHeight.Count

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r : ℕ} {G w u v t : List (Arc d)}
  {W : Finset (Fin d)} {x : Row d} {H : ℕ → Space d} {i j k : Fin d}

namespace Heights

variable {f : Price d} {z : Stock d} {X Y Z : Stocking d}
variable {s : ℕ → Config d}

open Finset

def rate (d M L V : ℕ) := factor d M + L * (d * (d * 2)) * V

def stepCost (d M L V : ℕ) := (V+1) * rate d M L V

theorem rate_pos (d M L V : ℕ) : 0 < rate d M L V :=
  Nat.add_pos_left (by simp [factor]) _

theorem Stream.prefix (hs : Stream H s V n) (hb : b ≤ n) : Stream H s V b :=
  ⟨fun a ha => hs.step a (ha.trans_le hb),
    fun _ _ h g => hs.space _ _ h (g.trans hb),
    fun _ _ h g => hs.free _ _ h (g.trans hb)⟩

theorem stage (hr : ∀ p, dimension (H p) ≤ 2) (hm : ∀ p, SmallSpace (H p) M)
    (hs : Stream H s V n) (hb : Initial s B n) (hpos : 0 < B)
    (hl : (seen s n).card ≤ L) (ha : a ≤ n) (i : Fin d) :
    (s a).stock i ≤ B * rate d M L V := by
  have h₀ : Linear.Bounded (factor d M * B) (s 0).stock := by
    obtain ⟨b,hb,_,hg⟩ := hb 0 (Nat.zero_le _)
    rw [Nat.eq_zero_of_le_zero hb] at hg
    exact hg.mono (Nat.le_mul_of_pos_left B (by simp [factor]))
  have hcard := (count hr hm hs hb).trans
    (Nat.mul_le_mul hl (Nat.mul_le_mul_left d (Nat.mul_le_mul_left d
      (by omega : B+1 ≤ B*2))))
  apply (gain hs h₀ n le_rfl a ha i).trans
  apply (Nat.add_le_add_left (Nat.mul_le_mul_right V hcard) _).trans
  unfold rate
  exact le_of_eq (by ring)

theorem first (ha : a ≤ n) (P : ℕ → Prop) (hp : P 0)
    (hp' : ∀ b < n, (seen s b).card < (seen s n).card → P (b+1)) :
    ∃ b ≤ a, (s b).pc = (s a).pc ∧ P b := by
  have he : ∃ b, (s b).pc = (s a).pc := ⟨a,rfl⟩
  have hle : Nat.find he ≤ a := Nat.find_min' he rfl
  have hf := Nat.find_spec he
  refine ⟨_,hle,hf,?_⟩
  cases ht : Nat.find he with
  | zero => exact hp
  | succ b =>
    rw [ht] at hle
    apply hp' b (by omega)
    apply card_lt_card
    constructor
    · intro c hc
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hc
      rw [mem_range] at hm
      exact visited (by omega)
    · intro h
      obtain ⟨c,hc,hpc⟩ := mem_image.mp (h (visited ha))
      exact Nat.find_min he (by rw [ht];exact mem_range.mp hc) hpc

theorem by_controls (hr : ∀ p, dimension (H p) ≤ 2) (hm : ∀ p, SmallSpace (H p) M)
    (hi : Linear.Bounded A (s 0).stock) (hs : Stream H s V n)
    (hl : (seen s n).card ≤ L) (hc : (seen s n).card ≤ m) :
    ∀ a ≤ n, ∀ i, (s a).stock i ≤ (1+A) * stepCost d M L V ^ m := by
  induction m generalizing n with
  | zero =>
    exact ((card_pos.mpr ⟨_,visited le_rfl⟩).not_ge hc).elim
  | succ m ih =>
    let R := stepCost d M L V
    let T := (1+A) * R^m
    have hr₀ : 0 < R := Nat.mul_pos (Nat.succ_pos _) (rate_pos ..)
    have ht : 0 < T := by unfold T;positivity
    have hB : A ≤ T * (V+1) := (Nat.le_add_left A 1).trans
      ((Nat.le_mul_of_pos_right _ (pow_pos hr₀ m)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    have h₀ : Initial s (T*(V+1)) n := by
      intro a ha
      apply first ha (fun b => Linear.Bounded (T*(V+1)) (s b).stock) (hi.mono hB)
      intro b hb hm' i
      have hu : (s b).stock i ≤ T :=
        ih (hs.prefix hb.le) (hm'.le.trans hl) (by omega) b le_rfl i
      apply (hs.step b hb i).trans
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
      exact Nat.add_le_add (Nat.le_mul_of_pos_left _ ht) hu
    intro a ha i
    rw [pow_succ,← Nat.mul_assoc]
    change _ ≤ T * ((V+1) * rate d M L V)
    rw [← Nat.mul_assoc]
    exact stage hr hm hs h₀ (Nat.mul_pos ht (Nat.succ_pos _)) hl ha i

end Heights
end VASS.Ordinary.Raw.Terminal
