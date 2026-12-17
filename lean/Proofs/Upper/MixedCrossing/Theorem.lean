import Proofs.Upper.MixedCrossing.Route
import Proofs.Upper.MixedCrossing.Access
import Statements.WideHigher
import Proofs.Upper.RankDefect.Loss

/-! A direct price in the mixed case. Neither the prescribed level
nor any ledger premise is needed for a recurrent support. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {β : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}
variable {i : Fin d} {ξ η : Stocking d} {u v : List (Arc d)} {a' : Arc d}

theorem mixed_price :
    ∃ c g, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
        (A : Chunk d) (n L P r s h U : ℕ),
      2 ≤ r → d ≤ n → P ≤ n → d ≤ L → P ≤ L → Alphabet G P →
      cycleSpace G ≤ H → A.Good G s h U → rankOn H A.after ≤ 1 →
      rankOn (silentSpace H A.after) A.waiting = r+1 → Cancels A.word A.after →
      ReachControl A.word A.finish.pc A.start.pc →
      Priced G J A n L r s h U c g := by
  obtain ⟨c,hc⟩ := route_price
  obtain ⟨g,hg⟩ := mixed_access
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨e,he⟩ := h.add ((h.add (.const 1)).mul (h.elementary g))
  refine ⟨c+1+e+1,g,?_⟩
  intro d G H J A n L P r s h U hr hd hp hd' hp' ha hspace hu hD hR ho hb
  let T := min n L
  let M := L + (s+1)*elementary g T
  obtain ⟨K,f,C,js,bs,hK,hV,hm,hf,hw,hi,hroute,hcount⟩ :=
    hg G H A T P s h U (le_min hd hd') (le_min hp hp') ha hspace hu hD ho hb
  have hL : L ≤ M := Nat.le_add_right ..
  have hl : K.length ≤ M := hK.trans (Nat.le_add_left ..)
  have hv : BoundUpdates K M := fun _ h i => (hV _ h i).trans ((min_le_right ..).trans hL)
  have hn := (hcount.trans (elementary_mono _ (min_le_left ..))).trans (Nat.le_add_right _ 1)
  have hM : M ≤ elementary e (L+s) := by
    apply le_trans _ (he (L+s))
    exact Nat.add_le_add (Nat.le_add_right ..) (Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.le_add_left ..) _)
      (elementary_mono _ ((min_le_right ..).trans (Nat.le_add_right ..))))
  exact (hc G K H J A C f n M r s h U g js bs hr (hd'.trans hL) hl hv hspace hu hm hf hw
    hR hi hroute hn).expand hr hM

theorem mixed_ten_price :
    ∃ c g, ∀ (G : List (Arc 10)) (H : Space 10) (J : Finset (Fin 10))
        (A : Chunk 10) (n L s h U B : ℕ),
      10 ≤ n → 10 ≤ L → cycleSpace G ≤ H → Responsive J H →
      GoodOrigin G H J A n L 4 B → HardPiece G H J A n L 4 s h U →
      Cancels A.word A.after → ReachControl A.word A.finish.pc A.start.pc →
      Priced G J A n L 4 s h U c g := by
  obtain ⟨c,g,hc⟩ := mixed_price
  refine ⟨c,g,?_⟩
  intro G H J A n L s h U B hd hd' hg hw ho ha hm hb
  obtain ⟨i,hi,_⟩ := hm.both
  have h₁ := hw.rank (ha.waiting (ha.good.progress.1 hi)) hi
  have h₂ := ha.residual hg
  have h₃ := ha.projected hg
  have h₄ := rankOn_silent H ha.good.progress.1
  have h₅ : dimension H ≤ 9 := by cases ho.origin <;> omega
  obtain ⟨P,hp,hp',hP⟩ := ho.letters (by omega)
  exact hc G H J A n L P 4 s h U (by omega) hd hp hd' hp' hP hg ha.good (by omega)
    (by omega) hm hb

end VASS.Ordinary.Raw.Terminal.Outer
