import Proofs.Upper.ReversePayment.Balance

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}
    [Fintype K]
    {P : Job n I J} {v : K → Step n I J} {x : K → ℝ} {w : D → Step n I J}
    {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {r η : ℝ} {i : I} {j : J}
    {B δ : ℝ} {q : Quote I J} {z : Step n I J}
    {g : ℕ} {k : K} {F : Account I} {date : K → ℕ} {c : K → I → ℝ}

theorem reverse_signs (hp : Plan P v x) (hc : P.Consistent) (q : Quote I J)
    (t h : ℕ) (i : I ⊕ J) :
    (∀ k, through v x h k ≠ 0 → (reverseDate h ∘ v) k = t → 0 ≤ (q.reverseChange ∘ v) k i) ∨
    (∀ k, through v x h k ≠ 0 → (reverseDate h ∘ v) k = t → (q.reverseChange ∘ v) k i ≤ 0) := by
  have e (k) (hx : through v x h k ≠ 0) (ht : (reverseDate h ∘ v) k = t) :
      (v k).time.val = h-1-t := by
    have hs : (v k).time.val < h := by
      by_contra hn
      simp [through,hn] at hx
    simp only [Function.comp_apply,reverseDate] at ht
    omega
  rcases i with i|j
  · rcases hc.signs (h-1-t) i with hs|hs
    · right
      intro k hx ht
      simp only [Function.comp_apply,Quote.reverseChange,Sum.elim_inl]
      split
      · exact neg_nonpos.mpr (hs _ (hp.legal k) (e k hx ht))
      exact le_rfl
    left
    intro k hx ht
    simp only [Function.comp_apply,Quote.reverseChange,Sum.elim_inl]
    split
    · exact neg_nonneg.mpr (hs _ (hp.legal k) (e k hx ht))
    exact le_rfl
  exact .inl fun k _ _ => hc.fees _ (hp.legal k) j

theorem carry_nonneg (hp : Plan P v x) (hc : P.Consistent) (q : Quote I J)
    (h t : ℕ) (hg : g ≤ n) : 0 ≤ q.carry P v x h t g := by
  rintro (i|j)
  · change 0 ≤ if 0 < q.rate t i then P.stock v x g i else 0
    split
    · exact hp.stock_nonneg hc.request hg i
    exact le_rfl
  change 0 ≤ unspent v x h g j
  apply Finset.sum_nonneg
  intro k _
  split
  · exact mul_nonneg (hp.nonneg k) (hc.fees _ (hp.legal k) j)
  exact le_rfl

theorem reverse_pays (hp : Plan P v x) (hc : P.Consistent) (q : Quote I J)
    (hh : h ≤ n) : (q.back P v x h).Pays h (reverseDate h ∘ v) (q.reverseChange ∘ v)
      (through v x h) := by
  have hl (t : ℕ) : 0 ≤ (q.back P v x h).input t :=
    carry_nonneg hp hc q h (h-1-t) (show h-t ≤ n by omega)
  have hr (t : ℕ) : 0 ≤ (q.back P v x h).output t :=
    carry_nonneg hp hc q h (h-1-t) (show h-1-t ≤ n by omega)
  refine ⟨?_,?_,?_,fun t _ => hl t,fun t _ => hr t,?_,fun _ ht => reverse_balance P v x q ht⟩
  · intro k
    change 0 ≤ if (v k).time.val < h then x k else 0
    split
    · exact hp.nonneg k
    exact le_rfl
  · intro k
    dsimp only [Function.comp_apply,reverseDate,through]
    split <;> first | omega | simp
  · intro s t hst
    rintro (i|j)
    · exact max_le_max le_rfl (q.decreasing (show h-1-t ≤ h-1-s by omega) i)
    exact le_rfl
  intro t ht i
  exact aligned_payment (hl t i) (hr t i) (reverse_balance P v x q ht i) (reverse_signs hp hc q t h i)

end VASS.Linear.Timeline
