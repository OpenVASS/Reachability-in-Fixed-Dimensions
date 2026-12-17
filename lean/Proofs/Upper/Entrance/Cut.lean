import Statements.Entrance
import Proofs.Upper.Capped.Paste

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g : List (Arc d)} {cs : List (List (Arc d))}
variable {K R T l z : ℕ} {I J : Finset (Fin d)} {b f g₁ g₂ : Row d}
variable {N O W : ℕ}
variable {P : Limits}


theorem missed (h : ¬Reaches x w i B) : Below {i} x w B := by
  intro u v e j hj
  obtain rfl := Finset.mem_singleton.mp hj
  exact le_of_not_ge fun ht => h ⟨u,v,e,ht⟩

theorem Below.excludes (h : Below S x w A) (hi : i ∈ S) (ha : A < B) :
    ¬Reaches x w i B := by
  rintro ⟨u,v,e,hg⟩
  have := h _ _ e i hi
  omega

theorem Below.exit (h : Below S x w A) (i) (hi : i ∈ S) :
    (x + effect w) i ≤ A := h w [] (List.append_nil _).symm i hi

theorem Below.single (h : Below S x w A) (ha : ∀ i, (a.change i).natAbs ≤ V) :
    Below S x (w ++ [a]) (A+V) := by
  intro u v he i hi
  rcases List.append_eq_append_iff.mp he with ⟨s,rfl,hv⟩|⟨s,hs,_⟩
  · rcases List.append_eq_singleton_iff.mp hv.symm with ⟨rfl,_⟩|⟨rfl,_⟩
    · rw [List.append_nil];exact (h.exit i hi).trans (Int.ofNat_le.mpr (Nat.le_add_right _ _))
    · have h₁ := h.exit i hi
      rw [Pi.add_apply] at h₁
      rw [effect_append,effect_cons,effect_nil]
      have := ha i
      omega
  · exact (h _ _ hs _ hi).trans (Int.ofNat_le.mpr (Nat.le_add_right _ _))

theorem last_needed (hs : ∀ i ∈ S, Reaches x w i Z) :
    (∀ i ∈ S, Reaches x [] i Z) ∨
    ∃ u a v j, w = (u ++ [a]) ++ v ∧ j ∈ S ∧ Below {j} x u Z ∧
      ∀ i ∈ S, Reaches x (u ++ [a]) i Z := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl hs
  | append_singleton w a ih =>
    by_cases h : ∀ i ∈ S, Reaches x w i Z
    · rcases ih h with h'|⟨u,b,v,j,rfl,hj,hb,hg⟩
      · exact Or.inl h'
      · exact Or.inr ⟨u,b,v ++ [a],j,List.append_assoc ..,hj,hb,hg⟩
    · push Not at h
      obtain ⟨j,hj,hn⟩ := h
      exact Or.inr ⟨w,a,[],j,(List.append_nil _).symm,hj,missed hn,hs⟩

theorem Reaches.later (h : Reaches x (u ++ v) i B) (hn : ¬Reaches x u i B) :
    Reaches (x + effect u) v i B := by
  obtain ⟨s,t,e,he⟩ := h
  rcases List.append_eq_append_iff.mp e with ⟨l,rfl,hv⟩ | ⟨l,hl,_⟩
  · rw [effect_append,← add_assoc] at he
    exact ⟨l,t,hv,he⟩
  · exact (hn ⟨_,_,hl,he⟩).elim

theorem legal_cut (h : Legal S x (u ++ v)) : Legal S x u ∧ Legal S (x + effect u) v := by
  constructor
  · rintro a b rfl i hi
    exact h _ (b ++ v) (List.append_assoc ..) i hi
  · rintro a b rfl i hi
    rw [Pi.add_apply,add_assoc,← effect_append]
    exact h _ _ (List.append_assoc ..).symm i hi

theorem Comparison.after (h : Comparison G p q S I x b (u ++ v) B)
    (hw : Walk G r v q) (hs : F ⊆ S) (hb : Below F x u Y) (he : Y < B) :
    Comparison G r q F (I ∩ F) (x + effect u) b v B := by
  have hl := (legal_cut h.legal).2
  refine ⟨hw,fun _ _ e _ hi => hl _ _ e _ (hs hi),?_,Finset.inter_subset_right,?_⟩
  · intro i hi
    rw [Pi.add_apply,add_assoc,← effect_append];exact h.small _ (hs hi)
  · intro i hi
    obtain ⟨hi,hf⟩ := Finset.mem_inter.mp hi
    exact (h.hits i hi).later (hb.excludes hf he)

end VASS.Ordinary.Travel
