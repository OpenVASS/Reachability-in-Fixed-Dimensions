import Proofs.Upper.Gains.Inventory
import Proofs.Upper.Gains.Small

/-! Apply the integer alternative to the full list of actual simple
cycles restricted to an arbitrary selected set. -/

namespace VASS.Ordinary

namespace Gain

def multiplicity (s : ℕ) :=
  (Price.count s+s)*Linear.box (Price.count s+s) s (s*2^s+1)

def length (s : ℕ) := Price.count s * multiplicity s * s

theorem quantitative {d : ℕ} (A : Instance d) (rev : Bool) (S : Finset (Fin d)) :
    (∃ cs, Gaining A.graph rev S cs ∧ cs.flatten.length ≤ length A.size) ∨
      (∃ f, Blocks A.graph rev S f ∧ Linear.Bounded (Price.weight A.size) f) := by
  obtain ⟨L,hl,he⟩ := cycle_list A.graph
  let R := fun (j : Fin L.length) (i : S) => cycleRow rev (L.get j) i
  have hs (j) := (he _).mp (L.get_mem j)
  have hf : Linear.Fits (A.size*2^A.size+1) R := by
    intro j i
    have ht := Nat.le_succ_of_le (A.cycle_bound (hs j) i)
    cases rev <;> simpa [R,cycleRow] using ht
  have hm : L.length ≤ Price.count A.size := hl.trans
    ((Nat.pow_le_pow_left (Nat.succ_le_succ A.count_le) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) A.count_le))
  have hd : S.card ≤ A.size := (Finset.card_le_univ S).trans
    ((Fintype.card_fin d).le.trans A.width_le)
  rcases Linear.small_alternative _ R (Nat.succ_pos _) hf with ⟨x,hx,hb⟩|⟨y,hy,hb⟩
  · rw [Fintype.card_fin,Fintype.card_coe] at hb
    have hb' : Linear.Bounded (multiplicity A.size) x :=
      hb.mono (Nat.mul_le_mul (Nat.add_le_add hm hd)
        (Linear.box_mono (Nat.add_le_add hm hd) hd le_rfl))
    left
    refine ⟨inventory L.get x,⟨?_,?_⟩,(total hb' hs).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) A.count_le)⟩
    · intro c hc
      obtain ⟨j,rfl⟩ := member hc
      exact hs j
    · intro i hi
      rw [read_inventory]
      exact hx ⟨i,hi⟩
  · rw [Fintype.card_fin,Fintype.card_coe] at hb
    have hb' : Linear.Bounded (Price.weight A.size) y :=
      hb.mono (Linear.box_mono (Nat.add_le_add hd hm) hm le_rfl)
    right
    obtain ⟨i,hi⟩ := hy.1
    refine ⟨onSet S y,⟨⟨i,by simpa [onSet] using hi⟩,fun j hj => by simp [onSet,hj],?_⟩,
      onSet_bounded hb'⟩
    intro w hw
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ((he w).mpr hw)
    rw [opposite_cost,onSet_read]
    exact neg_nonneg.mpr (hy.2 j)

open Bounds

theorem length_elementary : Within Price.family length := by
  have hs := Price.basic
  have hn : Within Price.family Price.count := (hs.add (.const 1)).pow hs
  have hm := hs.mul ((Within.const 2).pow hs)
  have hw : Within Price.family multiplicity :=
    (hn.add hs).mul ((((Within.const 2).mul (((hn.add hs).add (.const 1)).mul
      (hm.add (.const 1)))).add (.const 1)).pow hs)
  exact (hn.mul hw).mul hs

theorem weight_elementary : Within Price.family Price.weight := by
  have hs := Price.basic
  have hn : Within Price.family Price.count := (hs.add (.const 1)).pow hs
  have hm := hs.mul ((Within.const 2).pow hs)
  exact (((Within.const 2).mul (((hs.add hn).add (.const 1)).mul
    (hm.add (.const 1)))).add (.const 1)).pow hn

end Gain

theorem bounded_alternative : BoundedAlternative := by
  obtain ⟨c,hc⟩ := Gain.length_elementary.pair Gain.weight_elementary
  refine ⟨c,?_⟩
  intro d A rev S
  rcases Gain.quantitative A rev S with ⟨cs,hcs,hl⟩|⟨f,hf,hb⟩
  · exact Or.inl ⟨cs,hcs,hl.trans (hc _).1⟩
  · exact Or.inr ⟨f,hf,hb.mono (hc _).2⟩

theorem cycle_alternative : CycleAlternative := by
  intro d G rev S
  constructor
  · rintro ⟨cs,hcs⟩
    exact hcs.excludes
  · intro h
    let x : Config d := ⟨0,fun _ => 0⟩
    rcases Gain.quantitative ⟨x,x,G⟩ rev S with ⟨cs,he,_⟩|⟨f,hf,_⟩
    · exact ⟨cs,he⟩
    · exact (h ⟨f,hf⟩).elim

end VASS.Ordinary
