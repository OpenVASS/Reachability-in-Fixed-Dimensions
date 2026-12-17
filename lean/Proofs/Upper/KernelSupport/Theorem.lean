import Proofs.Upper.KernelSupport.Full
import Proofs.Upper.KernelSupport.Rank

/-! At the largest possible after-rank, the long case reduces to
the uniform room payment. In dimension ten the after set need only
be nonempty. The small-space assumption can be replaced by a rank
test on the actual graph. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}

theorem kernel_long (hh : UniformRoom) (b : ℕ) :
    ∃ c g, ∀ {d r : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (A : Chunk d) (n L s h U : ℕ),
      3 ≤ r → d ≤ n → d ≤ L → G.length ≤ L → cycleSpace G ≤ H → Supported J H →
      Origin G H J A n L r (elementary b (L+s)) → HardPiece G H J A n L r s h U →
      n < G.length → r ≤ rankOn H A.after + 3 → NoOpposite A.word A.after →
      (SmallSpace H L ∨ r ≤ rankOn (cycleSpace G) A.after + 3) →
      Priced G J A n L r s h U c g := by
  obtain ⟨c,g,hk⟩ := kernel_full (kernel_uniform hh) b
  refine ⟨c,g,?_⟩
  intro d r G H J A n L s h U hr hd hd' hl hg hj ho ha hn ht hno he
  obtain ⟨heq,hw,_,P,hp,hp',hf⟩ := ha.top_kernel hg ho hn ht
  exact hk G H J A n L P s h U hr (by omega) hd hp hd' hp' hl hg hj hf hno
    (he.imp_right (ha.full_waiting hg hw.le))

theorem kernel_ten (hh : UniformRoom) (b : ℕ) :
    ∃ c g, ∀ (G : List (Arc 10)) (H : Space 10) (J : Finset (Fin 10))
      (A : Chunk 10) (n L s h U : ℕ),
      10 ≤ n → 10 ≤ L → G.length ≤ L → cycleSpace G ≤ H → Supported J H → Responsive J H →
      Origin G H J A n L 4 (elementary b (L+s)) → HardPiece G H J A n L 4 s h U →
      n < G.length → A.after.Nonempty → NoOpposite A.word A.after →
      (SmallSpace H L ∨ 0 < rankOn (cycleSpace G) A.after) →
      Priced G J A n L 4 s h U c g := by
  obtain ⟨c,g,hk⟩ := kernel_long hh b
  refine ⟨c,g,?_⟩
  intro G H J A n L s h U hd hd' hl hg hj hw ho ha hn hne hno he
  obtain ⟨_,_,hafter,_⟩ := ha.ten_kernel hg hw ho hn rfl hne
  exact hk G H J A n L s h U (by omega) hd hd' hl hg hj ho ha hn (by omega) hno
    (he.imp_right (by omega))

end VASS.Ordinary.Raw.Terminal.Outer
