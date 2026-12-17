import Proofs.Upper.SiteForest.Path

namespace VASS.Ordinary.Travel.Pricing

open Finset Span
open scoped Classical

variable {s r u v w : Span} {t a b j n h p : ℕ} {z q : ℕ → Prop} {f g : ℕ → ℝ}
  {O : Type} {U V P : Finset O} {G H : Layout O} {i k : O}
  {K : Type} {B : Finset K} {date : K → ℕ}

namespace Layout

open Linear.Tree

variable [DecidableEq O] {c : K → Finset (Key w O)} {Q : Finset (Key w O)}

theorem shape_rec (hs : s.inside w) (hn : G.Nested s U)
    (ho : U.Nonempty → (G.roots s U).Nonempty)
    (hp : Q.card + U.card ≤ p) (hh : U.card ≤ h)
    (hd : ∀ a ∈ B, date a ∈ s.times) (hc : ∀ a ∈ B, c a ⊆ Q ∪ G.path w U (date a)) :
    Shape p c h Q B := by
  induction h generalizing s U B Q with
  | zero =>
    have he : U = ∅ := card_eq_zero.mp (by omega)
    exact .leaf (by omega) (by simpa [he,path] using hc)
  | succ h ih =>
    rcases U.eq_empty_or_nonempty with he|he
    · exact .leaf (by omega) (by simpa [he,path] using hc)
    obtain ⟨i,hi⟩ := ho he
    obtain ⟨hi,hw⟩ := mem_roots.mp hi
    let V := U.erase i
    let R := insert (G.key w s.lo i) Q
    have hV : V.card + 1 = U.card := card_erase_add_one hi
    have hR : R.card ≤ Q.card + 1 := card_insert_le _ _
    have ht : ∀ a ∈ B, c a ⊆ R ∪ G.path w V (date a) :=
      fun a ha => (hc a ha).trans (path_erase hs hw (hd _ ha))
    refine .node _ (subset_insert ..) (show R.card ≤ p by omega) (path_separate hs hd ht) ?_
    intro j hj
    obtain ⟨r,hr,hf⟩ := path_part hd hj
    have h₁ := (mem_parts.mp hr).2.1
    have hv := hn.sub (inside.refl s) (show V ⊆ U from erase_subset ..)
    exact ih (h₁.trans hs) (hv.sub h₁ Subset.rfl) (hv.piece_roots r hr) (show R.card + V.card ≤ p by omega)
      (by omega) hf (fun a ha => ht a (mem_filter.mp ha).1)

theorem Nested.shape (hn : G.Nested s U) (B : Finset K) (date : K → ℕ) (p : ℕ)
    (hp : U.card < p) (hd : ∀ a ∈ B, date a ∈ s.times) :
    Shape p (fun a => G.path s U (date a)) p ∅ B := by
  cases p with
  | zero => omega
  | succ p =>
    have hc : ∀ a ∈ B, G.path s U (date a) ⊆ ∅ ∪ G.path s U (date a) :=
      fun _ _ => subset_union_right
    refine .node _ Subset.rfl (by simp) (path_separate (inside.refl s) hd hc) ?_
    intro j hj
    obtain ⟨r,hr,hf⟩ := path_part hd hj
    have h₁ := (mem_parts.mp hr).2.1
    exact shape_rec h₁ (hn.sub h₁ Subset.rfl) (hn.piece_roots r hr)
      (by simp;omega) (by omega) hf (fun a ha => hc a (mem_filter.mp ha).1)

end Layout

theorem site_forest : SiteForest :=
  fun {_} _ G s U hn => ⟨hn.piece_roots,G.pieces_sum s U,fun _ hd => hd.child hn,hn.shape⟩

end VASS.Ordinary.Travel.Pricing
