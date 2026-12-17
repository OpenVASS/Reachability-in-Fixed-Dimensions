import Proofs.Upper.KernelSupport.Lift
import Proofs.Upper.KernelRoom.Theorem

/-! Only controls and edges occurring in the word are relevant to
the cycle sign test. If the actual projection has full rank, then
the small-space hypothesis is unnecessary. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}

theorem Reads.support (ha : A.Good G s h U) : ∃ K, Reads G A K ∧ K ⊆ A.word := by
  let K := G.filter fun a => a ∈ A.word
  have hs : K ⊆ G := fun _ h => (List.mem_filter.mp h).1
  have ht : K ⊆ A.word := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have hu : A.word ⊆ K := fun _ h => List.mem_filter.mpr ⟨ha.run.subset h,decide_eq_true h⟩
  exact ⟨K,⟨hs,hu,List.length_filter_le ..⟩,ht⟩

theorem KernelFrame.restrict (ha : KernelFrame G H J A P L r s h U b) (hs : Reads G A K) :
    KernelFrame K H J A P L r s h U b :=
  { ha with
    good := hs.good ha.good
    level := fun _ _ _ he hw => ha.level _ _ _ he (hw.mono hs.1)
    letters := hs.alphabet ha.letters }

theorem KernelFrame.enlarge (ha : KernelFrame G H J A P L r s h U b) (hl : L ≤ M) :
    KernelFrame G H J A P M r s h U b := by
  obtain ⟨a,hb,hs,hv⟩ := ha.signs
  refine { ha with level := ?_,signs :=
    ⟨a,hb.mono (elementary_mono b (Nat.add_le_add_right hl _)),hs,hv⟩ }
  intro u v z he hw
  exact StoredLevels.move_level (x := z) (ha.level _ _ _ he hw)
    (Nat.add_le_add hl (Nat.mul_le_mul hl hl))

theorem KernelRate.on_word (hk : KernelRate d r b c g)
    (hr : 2 ≤ r) (hd : d ≤ n) (hp : P ≤ n) (hd' : d ≤ L) (hp' : P ≤ L)
    (hl : G.length ≤ L) (hg : cycleSpace G ≤ H) (hsmall : SmallSpace H L)
    (hj : Supported J H) (ha : KernelFrame G H J A P L r s h U b)
    (ho : NoOpposite A.word A.after) :
    Priced G J A n L r s h U c g := by
  obtain ⟨K,hK,hw⟩ := Reads.support ha.good
  apply hK.priced ha.good.nonempty
  exact hk K H J A n L P s h U hr hd hp hd' hp' (hK.2.2.trans hl)
    ((cycleSpace_mono hK.1).trans hg) hsmall hj (ha.restrict hK)
    (fun p u v hu hv => ho p u v (hu.mono hw) (hv.mono hw))

open Scales

theorem kernel_full (hh : UniformKernelRoom) (b : ℕ) :
    ∃ c g, ∀ {d r : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (A : Chunk d) (n L P s h U : ℕ),
      3 ≤ r → 0 < d → d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L →
      cycleSpace G ≤ H → Supported J H → KernelFrame G H J A P L r s h U b →
      NoOpposite A.word A.after →
      (SmallSpace H L ∨ rankOn (cycleSpace G) A.waiting = rankOn H A.waiting) →
      Priced G J A n L r s h U c g := by
  obtain ⟨a,g,ha⟩ := hh b
  obtain ⟨l,hl⟩ := request_budget g
  obtain ⟨f,hf⟩ := pick
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨v,hv⟩ := e.add (e.mul e)
  refine ⟨a+1+v+1+f,l,?_⟩
  intro d r G H J A n L P s h U hr hd hd' hp hd'' hp' hn hg hj hc ho hm
  have h₂ : 2 ≤ r := by omega
  obtain ⟨_,hem,hbound⟩ := hl d n hd'
  have hV : BoundUpdates G L := fun _ h i => (hc.letters.1 _ h i).trans hp'
  by_cases easy : dimension (silentSpace (cycleSpace G) A.waiting) ≤ 2
  · have h₀ : StockPath.contactCost d ≤ elementary l n + 1 :=
      (show StockPath.contactCost d ≤ requestWidth d g n by unfold requestWidth; omega).trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0 < d+d)).trans hbound)
    have hp : Priced G J A n L r s h U f l := by
      apply Priced.of_request h₀
      intro R p q hR h₁ h₂'
      subst s h
      exact hf G (cycleSpace G) J A L U R p q r _ hd'' hn hV
        (fun _ _ h => closed_space h) hc.good h₂ (Nat.succ_pos _) (.inl (.inr easy)) hR
    exact hp.relax (Nat.le_add_left ..) le_rfl
  have hL : L ≤ L+L*L := Nat.le_add_right ..
  have hsmall : SmallSpace H (L+L*L) := by
    rcases hm with small|he
    · exact StoredLevels.move_size small hL
    have hd₁ := rank_sum (cycleSpace G) A.waiting
    have hd₂ := rank_sum H A.waiting
    have := hc.silent
    have hH := equal_space hg (by omega)
    rw [← hH]
    exact cycle_size hn hV
  have hM : L+L*L ≤ elementary v (L+s) :=
    (show L+L*L ≤ elementary v L from hv L).trans (elementary_mono _ (Nat.le_add_right ..))
  have hprice := (ha hr).on_word h₂ hd' hp (hd''.trans hL) (hp'.trans hL)
    (hn.trans hL) hg hsmall hj (hc.enlarge hL) ho
  exact (hprice.expand h₂ hM).relax (Nat.le_add_right ..) (by omega)

end VASS.Ordinary.Raw.Terminal.Outer
