import Proofs.Upper.SelectionRank.Slice

namespace VASS.Ordinary.Raw.Terminal.Heights

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r X : ℕ} {H : ℕ → Space d} {s : ℕ → Config d}

open Finset

theorem firstAt_bound (hs : Stream H s V n) (hi : Linear.Bounded A (s 0).stock)
    (hc : (seen s n).card ≤ m+1)
    (ih : ∀ b < n, (seen s b).card ≤ m → Linear.Bounded A (s b).stock) :
    ∀ a ≤ n, Linear.Bounded (A+V) (s (firstAt s (s a).pc)).stock := by
  intro a ha
  obtain ⟨hl,hp⟩ := firstAt_spec s a
  cases he : firstAt s (s a).pc with
  | zero => exact hi.mono (Nat.le_add_right ..)
  | succ b =>
    rw [he] at hl
    have hn : b < n := by omega
    have lt : (seen s b).card < (seen s n).card := by
      apply card_lt_card
      constructor
      · intro p hp
        obtain ⟨c,hc,rfl⟩ := mem_image.mp hp
        rw [mem_range] at hc
        exact visited (by omega)
      · intro h
        obtain ⟨c,hc,hpc⟩ := mem_image.mp (h (visited ha))
        have hle := (firstAt_spec s c).1
        rw [hpc,he] at hle
        exact (mem_range.mp hc).not_ge hle
    exact fun i => (hs.step b hn i).trans (Nat.add_le_add_right (ih b hn (by omega) i) _)

/-- Recolour the whole prefix, including all first visits. The optional
tag for an exact return represents a zero-dimensional affine space. -/
theorem Stream.refine (hs : Stream H s V n)
    (hr : ∀ p, dimension (H p) ≤ r+1) (hm : ∀ p, SmallSpace (H p) M)
    (hb : ∀ a ≤ n, Linear.Bounded B (s (firstAt s (s a).pc)).stock) :
    ∃ (K : ℕ → Space d) (u : ℕ → Config d),
      Stream K u V n ∧ (∀ a, (u a).stock = (s a).stock) ∧
      (∀ p, dimension (K p) ≤ r) ∧ (∀ p, SmallSpace (K p) (generatorSize d M 1)) ∧
      (seen u n).card ≤ (seen s n).card * (d*(B+1)+1) := by
  classical
  have he (a : ℕ) : ∃ t : Slice d B, a ≤ n → Slice.Holds H s a t := by
    by_cases ha : a ≤ n
    · obtain ⟨t,ht⟩ := slice_exists hs hb ha
      exact ⟨t,fun _ => ht⟩
    exact ⟨none,fun h => (ha h).elim⟩
  choose tag ht using he
  obtain ⟨f,hf⟩ := exists_injective_nat (ℕ × Slice d B)
  let K (p : ℕ) := sliceSpace H (Function.invFun f p).1 (Function.invFun f p).2
  let u (a : ℕ) : Config d := ⟨f ((s a).pc,tag a),(s a).stock⟩
  have eq {a b : ℕ} (he : (u a).pc = (u b).pc) :
      (s a).pc = (s b).pc ∧ tag a = tag b := Prod.mk.inj (hf he)
  refine ⟨K,u,⟨hs.step,?_,fun a b hab hb hp => hs.free a b hab hb (eq hp).1⟩,
    fun _ => rfl,fun _ => (sliceSpace_rank hr hm _ _).1,
    fun _ => (sliceSpace_rank hr hm _ _).2,?_⟩
  · intro a b hab hb hp
    change _ ∈ sliceSpace H (Function.invFun f (f ((s a).pc,tag a))).1
      (Function.invFun f (f ((s a).pc,tag a))).2
    rw [Function.leftInverse_invFun hf _]
    exact sliceSpace_mem hs hab hb (eq hp).1 (ht a (hab.le.trans hb))
      ((eq hp).2.symm ▸ ht b hb)
  · have hincl : seen u n ⊆ ((seen s n) ×ˢ (univ : Finset (Slice d B))).image f := by
      intro p hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨_,mem_product.mpr ⟨visited (Nat.le_of_lt_succ (mem_range.mp ha)),
        mem_univ (tag a)⟩,rfl⟩
    apply (card_le_card hincl).trans
    apply card_image_le.trans
    simp [Slice]

end VASS.Ordinary.Raw.Terminal.Heights
