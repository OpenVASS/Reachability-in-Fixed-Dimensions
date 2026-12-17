import Proofs.Upper.ConstantPrice.Cost

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Shorten

variable {d p n L B C D E M R k : ℕ} {I J K O : Type}
  {S : Setup} {t : K → Term d I J} {F U : K → Frame I}
  {c : K → Finset O} {T : K → O → I → ℤ} {ρ q : O → ℝ} {x : K → ℝ}
  {θ b : ℝ} {a : K} {w : List (Arc d)}

theorem constant_price : ConstantPrice := by
  intro d I J K O iI iJ iK iO S t F c T ρ x θ b p L B E M D R hs hc hx hb hθ ht hf ha hr hk hm
  choose U hu using fun a => shrink hs.width (t a) (F a) L S (hb.trans hθ)
  obtain ⟨q,hq,hy⟩ := shared_price hs.width hc ht hf ha hu (hb.trans hθ)
  refine ⟨U,q,hu,hq,hy,?_⟩
  have he := tree_price S t c (maps t T) (spaces t F) (spaces t U) ρ b θ p p E M D R x
    hs.prepared hc (fun a => local_rows hs (hc.width (mem_univ a)) (ht a) (hf a) (hu a)
      (ha a) (hr a) (hk a) (hm a)) hb hθ hx
  exact estimate he p L hx (hb.trans hθ) hs.prepared.precision

variable [Fintype I] [Fintype O] [Fintype J] [Fintype K]

theorem constant_loss (hs : Level S d (Fintype.card I) (Fintype.card J) p L B E M D R)
    (hc : Tree.Shape p c p ∅ univ) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (ht : ∀ a, Supported (T a) (c a)) (hf : ∀ a, (F a).Valid B)
    (ha : ∀ a, Agree (t a) (F a) (T a) ρ)
    (hr : ∀ a, (t a).Ready L R b) (hk : ∀ a, (t a).query.guard.card ≤ S.counters)
    (hm : ∀ a, (t a).query.Small M) :
    -(∑ a, x a * costs t a) ≤ constant p L S * b * bill t F T E x := by
  obtain ⟨U,_,_,_,_,he⟩ := constant_price S t F c T ρ x b b p L B E M D R
    hs hc hx hb le_rfl ht hf ha hr hk hm
  have hp := (mul_nonneg hb (sum_nonneg
    (fun a _ => mul_nonneg (hx a) ((U a).error_nonneg (changeOf (t a)))))).trans he
  linarith only [hp]

end VASS.Ordinary.Travel.Pricing
