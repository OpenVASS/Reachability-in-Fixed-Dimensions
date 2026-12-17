import Proofs.Upper.SparePayment.Floor
import Proofs.Upper.RankEases.Theorem
import Proofs.Upper.QuietPayment.Visits

/-! Each actual visit inherits the same floor and the whole variation bound. The movement space also contains its entrance. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
    {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
    {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
    {m : List (Stock d)} {α : Stock d} {v : Stock d}

open Retain Redemption Linear.Ledger

variable {a b t' j D M X N : ℕ} {T : Finset (Fin d)}
    {cs ds us vs : List (Visit d P)} {V' : Visit d P} {x' : Stock d}

def SpareRate (c : ℕ) : Prop :=
  ∀ {d L : ℕ} (H : Space d) (W T : Finset (Fin d)) (x : Stock d)
    (p : List (Stock d)) (A : ℝ) (F t : ℕ),
    1 ≤ t → SmallSpace H L → 0 < rankOn (silentSpace H W) T → x ∈ silentSpace H W →
    (∀ z ∈ p, z ∈ silentSpace H W) → 0 ≤ A → Ledger.Paid T x p → Ledger.Floor T x p A →
    travel T p ≤ F*A →
    ∃ n ≤ 2*((elementary c (d+L)+1)*t)*F+1, SpareEases (silentSpace H W) T t x p n

theorem spare_budget (hc : SpareRate c) (hg : cycleSpace G ≤ H)
    (hs : SmallSpace H L) (ht : 0 < rankOn (silentSpace H C.waiting) T)
    (hv : Visits G C a b cs) (hx : x' ∈ silentSpace H C.waiting)
    (hp : Ledger.Paid T x' (moves cs))
    (hh : ∃ A : ℝ, 0 ≤ A ∧ Ledger.Floor T x' (moves cs) A ∧ travel T (moves cs) ≤ N*A)
    (hn : N ≤ M) (hl : ∀ t : ℕ, 1 ≤ t → 2*((elementary c (d+L)+1)*t)*N+1 ≤ M*t) :
    SpareBudget (silentSpace H C.waiting) T M x' cs := by
  obtain ⟨A,hA,hf,hh⟩ := hh
  refine ⟨⟨A,hA,hf,hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hA)⟩,?_⟩
  intro t ht' us V vs he
  subst cs
  obtain ⟨l,hu,hv⟩ := hv.divide
  have h₁ : x'+(moves us).sum ∈ silentSpace H C.waiting :=
    Alphabet.Entrances.after (I:=Alphabet.silent_entrances H C P hg) hx hu
  have h₂ := silent_offers hg hv.bounds.2.1.source
  rw [moves_append,moves_cons] at hp hf hh
  have hf' : Ledger.Floor T (x'+(moves us).sum) V.moves A :=
    fun _ hu' => hf.last _ (List.prefix_append_of_prefix hu')
  obtain ⟨n,hn',he⟩ := hc H C.waiting T _ V.moves A N t ht' hs ht h₁ h₂ hA
    hp.last.first hf' ((travel_infix T).trans hh)
  exact ⟨n,hn'.trans (hl t ht'),he⟩

end VASS.Ordinary.Raw.Terminal.Outer
