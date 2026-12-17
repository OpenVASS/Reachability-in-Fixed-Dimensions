import Proofs.Upper.SiteForest.Depth

namespace VASS.Ordinary.Travel.Pricing

open Finset Span
open scoped Classical

variable {s r u v w : Span} {t a b j n h p : ℕ} {z q : ℕ → Prop} {f g : ℕ → ℝ}
  {O : Type} {U V P : Finset O} {G H : Layout O} {i k : O}
  {K : Type} {B : Finset K} {date : K → ℕ}

namespace Layout

theorem key_inj (G : Layout O) (s : Span) (t : ℕ) : Function.Injective (G.key s t) :=
  fun _ _ e => congrArg Prod.fst e

theorem label_bound (z : ℕ → Prop) (ht : t ∈ s.times) : label z t ≤ s.hi :=
  card_filter_le _ _ |>.trans ((card_range t).le.trans (mem_times.mp ht).2.le)

theorem key_eq (ha : a ∈ s.times) (hb : b ∈ s.times) :
    G.key s a i = G.key s b i ↔ label (G.cut i) a = label (G.cut i) b := by
  constructor
  · intro e
    have u := congrArg (fun x : Key s O => x.2.val) e
    simpa [key,min_eq_left (label_bound _ ha),min_eq_left (label_bound _ hb)] using u
  · intro e
    simp only [key,e]

variable [DecidableEq O] {c : K → Finset (Key w O)} {Q : Finset (Key w O)}

theorem path_card (G : Layout O) (s : Span) (U : Finset O) (t : ℕ) :
    (G.path s U t).card = U.card := card_image_of_injective _ (G.key_inj s t)

theorem key_mem (hi : i ∈ U) (G : Layout O) (w : Span) (t : ℕ) :
    G.key w t i ∈ G.path w U t := mem_image_of_mem _ hi

theorem path_separate (hs : s.inside w) (hd : ∀ a ∈ B, date a ∈ s.times)
    (hc : ∀ a ∈ B, c a ⊆ Q ∪ G.path w U (date a)) :
    Linear.Tree.Separate c B Q (fun a => label (G.split U) (date a)) := by
  intro a ha b hb i hi hi' hq
  obtain ⟨j,hj,he⟩ := mem_image.mp ((mem_union.mp (hc a ha hi)).resolve_left hq)
  obtain ⟨k,hk,hk'⟩ := mem_image.mp ((mem_union.mp (hc b hb hi')).resolve_left hq)
  have h₁ : j = k := congrArg Prod.fst (he.trans hk'.symm)
  subst k
  exact label_split_eq hj ((key_eq (hs.times (hd _ ha)) (hs.times (hd _ hb))).mp
    (he.trans hk'.symm))

omit [DecidableEq O] in
theorem path_part (hd : ∀ a ∈ B, date a ∈ s.times) {j : ℕ}
    (hj : j ∈ B.image (fun a => label (G.split U) (date a))) :
    ∃ r, r ∈ s.parts (G.split U) ∧
      ∀ a ∈ Linear.Tree.part B (fun a => label (G.split U) (date a)) j, date a ∈ r.times := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
  obtain ⟨r,hr,ht⟩ := exists_block (G.split U) (hd _ ha)
  exact ⟨r,mem_parts.mpr hr,fun b hb => (hr.fiber ht (hd _ (mem_filter.mp hb).1)).mpr
    (mem_filter.mp hb).2⟩

theorem path_erase (hs : s.inside w) (hw : s.whole (G.cut i)) (ht : t ∈ s.times) :
    Q ∪ G.path w U t ⊆ insert (G.key w s.lo i) Q ∪ G.path w (U.erase i) t := by
  intro a ha
  rcases mem_union.mp ha with h|h
  · exact mem_union_left _ (mem_insert_of_mem h)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  by_cases he : j = i
  · subst j
    have hl := (mem_good ht).lo_mem
    rw [(key_eq (hs.times ht) (hs.times hl)).mpr (hw.eq ht hl)]
    exact mem_union_left _ (mem_insert_self ..)
  · exact mem_union_right _ (key_mem (mem_erase.mpr ⟨he,hj⟩) ..)

end Layout

end VASS.Ordinary.Travel.Pricing
