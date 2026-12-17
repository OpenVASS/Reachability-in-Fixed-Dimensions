import Proofs.Upper.TreeExtension.Finite
import Proofs.Upper.TreeSparsity.Theorem

namespace VASS.Linear.Tree

open Matrix Finset

variable {d p h n o L M : ℕ} {K O : Type} {c : K → Finset O}
    {A : K → O → ℤ} {w x : K → ℝ} {q : O → ℝ} {r u : ℝ} {z : Finset O}

open Ordinary.Travel.Pricing.Shorten

variable {P R : Finset O} {s : Finset K} {a : K}

theorem Shape.width (hs : Shape p c h P s) (ha : a ∈ s) : (c a).card ≤ p := by
  induction hs with
  | leaf hp hc => exact (card_le_card (hc a ha)).trans hp
  | node label _ _ _ _ ih =>
    exact ih _ (mem_image_of_mem label ha) (mem_filter.mpr ⟨ha,rfl⟩)

theorem Shape.pull {J : Type} {g : J → Finset O} (hs : Shape p c h P s)
    (f : J → K) (t : Finset J) (ht : ∀ a ∈ t, f a ∈ s)
    (hg : ∀ a ∈ t, g a ⊆ c (f a)) : Shape p g h P t := by
  induction hs generalizing t with
  | leaf hp hc => exact .leaf hp (fun a ha => (hg a ha).trans (hc _ (ht a ha)))
  | @node h P R s label hp hr sep child ih =>
    refine .node (label ∘ f) hp hr (fun a ha b hb i h₁ h₂ =>
      sep _ (ht a ha) _ (ht b hb) i (hg a ha h₁) (hg b hb h₂)) ?_
    intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    apply ih _ (mem_image_of_mem label (ht a ha))
    · exact fun b hb => mem_filter.mpr ⟨ht b ((part_sub ..) hb),(mem_filter.mp hb).2⟩
    · exact fun b hb => hg b ((part_sub ..) hb)

variable [Fintype K] [Fintype O]

theorem supported_inequality (hn : Fintype.card K ≤ n) (ho : z.card ≤ o)
    (hz : ∀ a, ∀ i ∉ z, A a i = 0) (ha : Fits L A) (hr : 0 ≤ r)
    (hw : ∀ a, w a ≤ r) (hq : ∀ a, w a ≤ evaluate (A a) q) (hx : 0 ≤ x) :
    x ⬝ᵥ w ≤ extendCost n o L * r * imbalance (transpose A) x := by
  classical
  let B (a : K) (i : ↥z) := A a i.val
  have hb (a) : w a ≤ evaluate (B a) (fun i => q i.val) := by
    refine (hq a).trans_eq ?_
    rw [evaluate,sum_subset (subset_univ z) (f:=fun i => (A a i:ℝ)*q i)
      (fun i _ hi => by simp [hz a i hi]) |>.symm,sum_subtype z (fun _ => Iff.rfl)]
    rfl
  refine (finite_inequality hn (by simpa using ho : Fintype.card ↥z ≤ o)
    (show Fits L B from fun a i => ha a i) hr hw hb hx).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) hr)
  change (∑ i : ↥z, |evaluate (transpose A i.val) x|) ≤ _
  rw [← sum_subtype z (fun _ => Iff.rfl) (fun i => |evaluate (transpose A i) x|)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ z) (fun _ _ _ => abs_nonneg _)

omit [Fintype K] in
theorem sparse_score [DecidableEq O] (hn : s.card ≤ n)
    (hc : ∀ a ∈ s, (c a).card ≤ p)
    (hz : ∀ a, ∀ i ∉ c a, A a i = 0) (ha : Fits L A) (hr : 0 ≤ r)
    (hw : ∀ a, w a ≤ r) (hq : ∀ a, w a ≤ evaluate (A a) q) (hx : ∀ a ∈ s, 0 ≤ x a) :
    score (castRows A) w (extendCost n (n*p) L * r) ∅ s x ≤ 0 := by
  let z := s.biUnion c
  have ho : z.card ≤ n*p := card_biUnion_le.trans ((sum_le_sum hc).trans
    (by simpa using Nat.mul_le_mul_right p hn))
  have he := supported_inequality (K:=↥s) (A:=fun a => A a.val)
    (x:=fun a => x a.val) (w:=fun a => w a.val) (by simpa using hn : Fintype.card ↥s ≤ n)
    ho (fun a i hi => hz a.val i (fun hu => hi (mem_biUnion.mpr ⟨_,a.property,hu⟩)))
    (fun a => ha a.val) hr (fun a => hw a.val) (fun a => hq a.val) (fun a => hx a.val a.property)
  rw [score,sdiff_empty,sub_nonpos,sum_subtype s (fun _ => Iff.rfl)]
  simp only [imbalance,eval_balance] at he
  refine he.trans_eq ?_
  congr 1
  exact sum_congr rfl fun i _ => by
    unfold balance
    rw [sum_subtype s (fun _ => Iff.rfl)]
    rfl

end VASS.Linear.Tree
