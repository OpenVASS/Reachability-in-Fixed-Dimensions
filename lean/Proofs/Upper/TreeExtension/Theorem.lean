import Proofs.Upper.TreeExtension.Support

namespace VASS.Linear.Tree

open Matrix Finset

variable {d p h n o L M : ℕ} {K O : Type} {c : K → Finset O}
    {A : K → O → ℤ} {w x : K → ℝ} {q : O → ℝ} {r u : ℝ} {z : Finset O}

theorem tree_extension : TreeExtension := by
  classical
  rintro K O iK iO p h L c A w r hs ha hz hr hw ⟨q,hq⟩
  apply dual (mul_nonneg (Nat.cast_nonneg _) hr)
  intro x hx
  obtain ⟨s,y,_,hn,hy,_,he⟩ := tree_sparsity p h c ∅ univ (castRows A) w
    (treeCost p h L*r) x hs (fun a _ i hi => by simp [castRows,hz a i hi]) (fun a _ => hx a)
  have hu : score (castRows A) w (treeCost p h L*r) ∅ univ x ≤ 0 :=
    he ▸ sparse_score hn (fun a _ => hs.width (mem_univ a)) hz ha hr hw hq hy
  simpa only [score,sdiff_empty,sub_nonpos,← eval_balance] using hu

variable [Fintype K] [Fintype O]

omit [Fintype K] in
theorem flat (p : ℕ) (hp : Fintype.card O ≤ p) (s : Finset K) :
    Shape p (fun _ => (univ : Finset O)) 1 ∅ s := by
  apply Shape.node (R:=univ) (fun _ => 0) (empty_subset _) (by simpa)
  · intro a _ b _ i _ _ _
    rfl
  · intro i _
    exact .leaf (by simpa) (fun _ _ => Subset.rfl)

theorem symmetric (hs : Shape p c h ∅ univ)
    (ha : Fits L A) (hz : ∀ a, ∀ i ∉ c a, A a i = 0)
    (hr : 0 ≤ r) (hq : ∀ a, |evaluate (A a) q| ≤ r) :
    ∃ y, (∀ a, evaluate (A a) y = evaluate (A a) q) ∧
      ∀ i, |y i| ≤ treeCost p h L * r := by
  let f : K ⊕ K → K := Sum.elim id id
  let B := Sum.elim A (fun a => - A a)
  have shape := hs.pull f univ (fun _ _ => mem_univ _) (g:=c ∘ f) (fun _ _ => Subset.rfl)
  have hb : Fits L B := by
    rintro (a|a) i
    · exact ha a i
    · simpa [B] using ha a i
  have ho : ∀ a, ∀ i ∉ (c ∘ f) a, B a i = 0 := by
    rintro (a|a) i hi
    · exact hz a i hi
    · simp [B,hz a i (show i ∉ c a from hi)]
  have hw (a) : evaluate (B a) q ≤ r := by
    cases a with
    | inl a => exact (abs_le.mp (hq a)).2
    | inr a =>
      change evaluate (-A a) q ≤ r
      rw [Ordinary.Travel.Pricing.Shorten.Rays.evaluate_neg,neg_le]
      exact (abs_le.mp (hq a)).1
  obtain ⟨y,hy,hb'⟩ := tree_extension p h L _ B _ r shape hb ho hr hw ⟨q,fun _ => le_rfl⟩
  refine ⟨y,fun a => le_antisymm ?_ (hy (.inl a)),hb'⟩
  have he : evaluate (-A a) q ≤ evaluate (-A a) y := hy (.inr a)
  simpa only [Ordinary.Travel.Pricing.Shorten.Rays.evaluate_neg,neg_le_neg_iff] using he

end VASS.Linear.Tree
