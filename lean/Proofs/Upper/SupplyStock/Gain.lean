import Proofs.Upper.SupplyStock.Cap
import Proofs.Upper.AdvanceStock.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {bs fs gs hs : List (Visit d P)} {l k j e f g : ℕ}
    {p₀ p₁ p₂ q₀ q₁ q₂ r₀ r₁ r₂ : List (Stock d)}

theorem letter_columns (d P : ℕ) :
    SmallColumns (d := d) (I := Letter d P) Letter.generates (columnBound d P) := by
  rintro I v ⟨a,_,rfl⟩
  refine ⟨_,?_,rfl⟩
  intro i
  have hi := (a i).isLt
  unfold Letter.row
  omega

/-- The height estimate only needs one maximum in the suffix per
requested site. These maxima can belong to different visits. -/
theorem Future.supply (h : Future J x vs ((E*(n*K+1) : ℕ)*β))
    (hj : J ⊆ T) (hc : mass T x ≤ β)
    (hg : CoversCuts T E x (pooled vs) q) (hi : i ∈ J) :
    n * (K * β) ≤ q.sum i := by
  obtain ⟨us,⟨ds,rfl⟩,hm⟩ := h i hi
  have hv : pooled us <+: pooled (us++ds) := ⟨pooled ds,(List.map_append ..).symm⟩
  have hs : (pooled us).sum = (moves us).sum := by
    clear hm hv hg h
    induction us with
    | nil => rfl
    | cons C us ih => rw [moves_cons,List.sum_append,← ih];rfl
  have h' := hg _ hv _ (hj hi)
  rw [hs] at h'
  rw [Pi.add_apply,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_one,mul_assoc] at hm
  have ha : ((n : ℝ)*K+1)*β < q.sum i + mass T x :=
    lt_of_mul_lt_mul_left (hm.trans_le h') (Nat.cast_nonneg _)
  linarith only [hc,ha]

def Advancer (d P n E : ℕ) :=
  ∀ (T : Finset (Fin d)) (Ω : Finset (Letter d P)) (vs us : List (Visit d P))
    (x : Stock d), vs.length ≤ n → Greedy.Uses Visit.letter Ω vs →
    Greedy.Complete Visit.letter Ω T.card us → Assigned Visit.letter Letter.generates vs (pooled vs) →
    Ledger.Paid T x (pooled vs) →
    ∃ r t, Advance Visit.letter Letter.generates T 0 x vs us (pooled vs) r t ∧
      CoversCuts T E x (pooled vs) r

theorem advancer : ∃ c, ∀ d P n : ℕ,
    let E := elementary c (d+n+columnBound d P)
    2 ≤ E ∧ Advancer d P n E := by
  obtain ⟨c,h⟩ := advance_stock
  exact ⟨c,fun d P n => ⟨(h d n _).1,fun T Ω vs us x =>
    (h d n _).2 Visit.letter Ω Letter.generates T vs us x _ (letter_columns d P)⟩⟩

end Retain
end VASS.Ordinary.Raw.Terminal
