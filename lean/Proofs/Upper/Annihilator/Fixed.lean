import Proofs.Upper.Annihilator.One

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Finset

noncomputable section

variable {d l r D L B M S P R W Q T c p q : ℕ} {G : List (Arc d)} {J U : Finset (Fin d)}
  {A : Spine d l r} {x y u v : Stocking d} {f : ℕ → Row d} {E F : End d}

namespace Panel

variable {I : Panel d l r} {Z : Fin d → Row d}

def pair {α : Type*} (a b : α) : Bool → α
  | false => a
  | true => b

theorem Ready.built_fixed (hi : I.Ready c M W S Q T) (he : I.ends = .fixed L B E F)
    (hz : I.Level Z M) (hs : 2^M ≤ S) (sc : Scale P R W S Q T) :
    I.Built (pair (plain I.active I.period E) (plain I.active I.period F)) Z M S Q T := by
  have had := hi.sides
  rw [he,Sides.Ready] at had
  obtain ⟨hp,hq,hl,hb,ha,hg⟩ := had
  have hd := hi.basis.pos
  have hu := hi.basis.le hi.valid
  refine ⟨hz,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [marks,he]
    cases i <;> rfl
  · intro i
    cases i
    · exact plain_space hz.forward ha
    · exact plain_space hz.backward hg
  · intro i
    cases i
    · exact plain_init hz.forward hz.support hd ha
    · exact plain_init hz.backward hz.support hd hg
  · intro i j
    cases i <;> exact le_rfl
  · intro i
    rw [he]
    funext j
    cases i <;> simp [pair,Sides.movement,plain,SideData.shift,Visits.project,evaluate]
  · intro a _ i
    cases i <;> intro j <;> nomatch j
  · have : 1 ≤ room M := (Nat.le_add_left 1 _).trans ample
    intro i
    cases i <;> simp [pair,plain,this]
  · intro i
    cases i
    · exact plain_add ha hu hb hl
    · exact plain_add hg hu hb hl
  · intro i
    cases i <;> intro j <;> nomatch j
  · intro X Y _ V h v n z x y hw hv hh hin hx hy hlev left right
    have hex := hi.exterior (s := []) (t := []) hz hx hy hlev
      (by rw [he];rfl) (by rw [he];rfl)
    obtain ⟨a,j,hj⟩ := plain_use ha hd hb hl hs hh hx left
    obtain ⟨b,k,hk⟩ := plain_use hg hd hb hl hs hh hy right
    rw [hp,hq,← hv] at hex
    rw [hp,← hv] at hj
    rw [hq,← hv] at hk
    obtain ⟨w,hw',hℓ⟩ := unscanned _ _ V _ P R W S T Q h v n z x y E F a b j k _
      sc (hi.correct hs hv) hi.basis hi.levels (weights hw) hin hex hj hk
    refine ⟨w,?_,hℓ.trans (Nat.mul_le_mul_left T (sc.s_pow (by decide)))⟩
    unfold Journey.atStock
    rw [hp,hq]
    exact hw'

end Panel
end
end VASS.Ordinary.Raw.Terminal
