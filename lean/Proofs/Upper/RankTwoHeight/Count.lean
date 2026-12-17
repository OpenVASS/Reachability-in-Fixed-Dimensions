import Proofs.Upper.RankTwoHeight.Stream

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r : ℕ} {G w u v t : List (Arc d)}
  {W : Finset (Fin d)} {x : Row d} {H : ℕ → Space d} {i j k : Fin d}

namespace Heights

variable {f : Price d} {z : Stock d} {X Y Z : Stocking d}
variable {s : ℕ → Config d}

open Finset

def seen (s : ℕ → Config d) (n : ℕ) := (range (n+1)).image fun a => (s a).pc

theorem visited (ha : a ≤ n) : (s a).pc ∈ seen s n :=
  mem_image.mpr ⟨a,mem_range.mpr (Nat.lt_succ_of_le ha),rfl⟩

open scoped Classical in
noncomputable def records (s : ℕ → Config d) (N n : ℕ) :=
  (range (n+1)).filter fun a => ∃ i, High s N a i

theorem recorded : a ∈ records s N n ↔ a ≤ n ∧ ∃ i, High s N a i := by
  simp [records]

theorem count (hr : ∀ p, dimension (H p) ≤ 2) (hm : ∀ p, SmallSpace (H p) M)
    (hs : Stream H s V n) (hb : Initial s B n) :
    (records s (factor d M * B) n).card ≤ (seen s n).card * (d * (d * (B+1))) := by
  let R := records s (factor d M * B) n
  have pick (x : R) : ∃ i j, High s (factor d M * B) x.val i ∧ Fallen (H (s x.val).pc) s B x.val j := by
    obtain ⟨ha,i,hi⟩ := recorded.mp x.property
    obtain ⟨j,hj⟩ := label hs hb ha hi
    exact ⟨i,j,hi,hj⟩
  choose I J h using pick
  let tag (x : R) : (seen s n) × Fin d × Fin d × Fin (B+1) :=
    (⟨(s x.val).pc,visited (recorded.mp x.property).1⟩,I x,J x,
      ⟨(s x.val).stock (J x),Nat.lt_succ_of_le (h x).2.2.1⟩)
  have sep (x y : R) (hxy : x.val < y.val) (he : tag x = tag y) : False := by
    simp only [tag,Prod.mk.injEq,Subtype.mk.injEq,Fin.mk.injEq] at he
    exact different hr hm hs hxy (recorded.mp y.property).1 (h x).1
      (he.2.1.symm ▸ (h y).1) (h x).2 he.1 (he.2.2.2.trans (by rw [he.2.2.1]))
  have hinj : Function.Injective tag := by
    intro x y he
    rcases lt_trichotomy x.val y.val with hxy|hxy|hxy
    · exact (sep x y hxy he).elim
    · exact Subtype.ext hxy
    · exact (sep y x hxy he.symm).elim
  simpa [R] using Fintype.card_le_of_injective tag hinj

theorem more (h : High s N (a+1) i) :
    (records s N a).card < (records s N (a+1)).card := by
  apply card_lt_card
  constructor
  · intro b hb
    exact recorded.mpr ⟨Nat.le_succ_of_le (recorded.mp hb).1,(recorded.mp hb).2⟩
  · intro he
    exact (Nat.not_succ_le_self a)
      (recorded.mp (he (recorded.mpr ⟨le_refl _,i,h⟩))).1

theorem gain (hs : Stream H s V n) (hi : Linear.Bounded N (s 0).stock) :
    ∀ a ≤ n, ∀ b ≤ a, ∀ i, (s b).stock i ≤ N + (records s N a).card * V := by
  intro a
  induction a with
  | zero =>
    intro _ b hb i
    rw [Nat.eq_zero_of_le_zero hb]
    exact (hi i).trans (Nat.le_add_right ..)
  | succ a ih =>
    intro ha b hb i
    have h₁ := ih (by omega)
    have hincl : records s N a ⊆ records s N (a+1) :=
      fun _ h => recorded.mpr ⟨Nat.le_succ_of_le (recorded.mp h).1,(recorded.mp h).2⟩
    have hle := Nat.add_le_add_left (Nat.mul_le_mul_right V (card_le_card hincl)) N
    by_cases he : (s b).stock i ≤ N + (records s N a).card * V
    · exact he.trans hle
    have h' : High s N b i := by
      refine ⟨by omega,fun c hc k => (h₁ c (by omega) k).trans_lt (lt_of_not_ge he)⟩
    have : b = a+1 := by
      by_contra hne
      exact he (h₁ _ (by omega) i)
    subst b
    apply (hs.step a ha i).trans
    apply (Nat.add_le_add_right (h₁ a le_rfl i) V).trans
    rw [Nat.add_assoc,← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right V (more h')) _

end Heights
end VASS.Ordinary.Raw.Terminal
