import Proofs.Upper.Strip.Wall

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : Arc d}

open Linear Linear.Grouping Linear.Ordered

def Located (G : List (Arc d)) (x y : Config d) :=
  (∃ u, Run G x u y) ∧ ReachControl G y.pc x.pc

theorem Located.initial (G : List (Arc d)) (x : Config d) : Located G x x :=
  ⟨⟨[],.nil _⟩,[],.nil _⟩

theorem Located.next (h : Located G x y) (hu : Run G y u z)
    (hr : ReachControl G z.pc y.pc) : Located G x z := by
  obtain ⟨⟨_,hw⟩,he⟩ := h
  exact ⟨⟨_,hw.append hu⟩,hr.trans he⟩

theorem Located.diff (hy : Located G x y) (hz : Located G x z) (hp : y.pc = z.pc) :
    liftMark y.stock - liftMark z.stock ∈ cycleSpace G := by
  obtain ⟨⟨u,hu⟩,w,hw⟩ := hy
  obtain ⟨⟨v,hv⟩,_⟩ := hz
  have hr : Walk G z.pc w x.pc := hp ▸ hw
  have he : liftMark y.stock - liftMark z.stock =
      liftRow (effect (u ++ w)) - liftRow (effect (v ++ w)) := by
    funext i
    simp only [Pi.sub_apply,liftMark,liftRow,effect_append]
    have eq : (y.stock i : ℤ) - z.stock i =
        effect u i + effect w i - (effect v i + effect w i) := by
      have := hu.effect_eq i
      have := hv.effect_eq i
      omega
    exact_mod_cast eq
  rw [he]
  exact (cycleSpace G).sub_mem (closed_space (hu.walk.append hw)) (closed_space (hv.walk.append hr))

theorem Parallel.agree (h : Parallel G i j) (hy : Located G x y) (hz : Located G x z)
    (hp : y.pc = z.pc) (he : y.stock i = z.stock i) : y.stock j = z.stock j := by
  have e := h _ (hy.diff hz hp) (by rw [Pi.sub_apply,liftMark,liftMark,he,sub_self])
  rw [Pi.sub_apply,liftMark,liftMark,sub_eq_zero] at e
  exact_mod_cast e

theorem equal_at (hg : cycleRank G ≤ 2) (hi : Live G i)
    (hh : ¬Parallel G i j) (hy : Located G x y) (hz : Located G x z)
    (hp : y.pc = z.pc) (he : y.stock i = z.stock i) (hf : y.stock j = z.stock j) :
    y = z := by
  have heq := separate hg hi.active hh (hy.diff hz hp) (cycleSpace G).zero_mem
    (by rw [Pi.sub_apply,liftMark,liftMark,he,sub_self];rfl)
    (by rw [Pi.sub_apply,liftMark,liftMark,hf,sub_self];rfl)
  apply Config.eq hp
  intro i
  have h := congrFun (sub_eq_zero.mp heq) i
  unfold liftMark at h
  exact_mod_cast h

end VASS.Ordinary.Raw.Plane
