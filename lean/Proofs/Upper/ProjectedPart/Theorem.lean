import Proofs.Upper.ProjectedPart.Cost
import Proofs.Upper.ProjectedStack.Stock

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d B E L M U N p q s h : ℕ} {G w u v : List (Arc d)}
  {W F K D : Finset (Fin d)} {A : Chunk d} {x y z : Config d}
  {t r : List (Site d)} {Y : Site d} {a : Arc d} {H : Space d}
  {P : Portion d} {ps : List (Portion d)} {b : Row d}

theorem Chunk.Good.below (ha : A.Good G s h U) :
    Below A.waiting (marking A.start) A.word U := by
  intro u v he i hi
  obtain ⟨z,hz,_⟩ := (show Run G A.start (u++v) A.finish from he ▸ ha.run).cut
  rw [marking,← hz.effect_eq]
  exact Int.ofNat_le.mpr (ha.ceiling i hi u v z he hz)

theorem Matched.pay (ht : Matched A.word E t) (hr : Run G A.start A.word A.finish) :
    (∀ i, ∀ u v, t = u ++ v → -(E : ℝ) ≤ (A.start.stock i : ℝ) + billSum u i) ∧
    ∀ i, |(A.start.stock i : ℝ) + billSum t i - A.finish.stock i| ≤ E := by
  constructor
  · intro i a b he
    obtain ⟨u,v,hw,h⟩ := ht.cuts a b he
    obtain ⟨z,hz,_⟩ := (show Run G A.start (u++v) A.finish from hw ▸ hr).cut
    have hs := (abs_le.mp (h i)).2
    linarith [real_effect hz i,Nat.cast_nonneg (α := ℝ) (z.stock i)]
  intro i
  rw [real_effect hr i,add_sub_add_left_eq_sub,abs_sub_comm]
  exact ht.close i

theorem Matched.select (ht : Matched A.word E t) (hr : Run G A.start A.word A.finish)
    (hp : Staged G A M t) (hn : t.length ≤ M) : Selected G D A M E t :=
  ⟨hp,hn,fun i _ => (ht.pay hr).1 i,(ht.pay hr).2⟩

theorem projected_part : ProjectedPart := by
  obtain ⟨c,hc⟩ := release_cuts
  obtain ⟨a,b,hb⟩ := Placed.budget c
  refine ⟨a,b,?_⟩
  intro d G A L s h U hd hl hv ha hp
  let B := (1+s)*elementary c (d+L+L)
  obtain ⟨K,ps,hs,hn,_,_⟩ := hc G A.waiting _ _ (marking A.start) A.word L L s hl hv hp
    ha.run.walk (actual ha.run (fun _ _ => rfl)) (fun _ h => Int.ofNat_le.mpr (ha.entry _ h))
  obtain ⟨t,ht,ht',he⟩ := hs.place ha.run rfl rfl (Finset.Subset.refl _) ha.below hl hv
  have hw : A.waiting.card ≤ d := by simpa using Finset.card_le_univ A.waiting
  have hn' : ps.length ≤ d+1 := by omega
  obtain ⟨hm,he'⟩ := hb d L s U hd
  have h₁ : routeCap d L B ≤ elementary a (L+s) := (Nat.le_add_right ..).trans hm
  have h₂ := ht'.trans ((Nat.mul_le_mul_right _ hn').trans ((Nat.le_add_left ..).trans hm))
  have h₃ := he.enlarge ((Nat.mul_le_mul_right _ hn').trans he')
  exact ⟨t,h₃.select ha.run ⟨B,K,ps,hs,ht.increase h₁⟩ h₂⟩

end VASS.Ordinary.Raw.Terminal
