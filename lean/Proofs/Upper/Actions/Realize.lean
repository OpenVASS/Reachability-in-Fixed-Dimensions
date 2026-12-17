import Proofs.Upper.Actions.Early

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g : List (Arc d)} {cs : List (List (Arc d))}
variable {K P R T l z : ℕ} {I J : Finset (Fin d)} {b g₁ g₂ : Row d}
variable {H N O W : ℕ}
variable {s : ℕ} {b' : Row d}
variable {tag : Arc d → Bool} {f : Arc d → List (Arc d)} {Q : ℕ}


theorem Sections.walk (h : Sections G b H R p q S x y u v) : Walk G p v q := by
  induction h with
  | tail _ hv _ _ _ => exact hv
  | step _ _ _ _ hv _ _ _ _ _ ih => exact hv.append ih

theorem Sections.old_walk (h : Sections G b H R p q S x y u v) : Walk G p u q := by
  induction h with
  | tail hu _ _ _ _ => exact hu
  | step _ _ _ hu _ _ _ _ _ _ ih => exact hu.append ih

theorem Allowed.from_cut (h : Allowed tag f S x (u ++ v) H Q)
    (he : ∀ i ∈ S, Before x u i H) :
    Allowed tag f S (x + effect u) v H Q := by
  constructor
  · rintro w a t rfl ha i hi hn
    have h₀ := (he i hi).no_hit (lt_of_not_ge fun hg => hn ⟨[],w,rfl,by simpa using hg⟩)
    apply h.early (u ++ w) a t (List.append_assoc ..).symm ha i hi
    exact fun hh => hn (hh.later h₀)
  · rintro w t rfl i hi hb hh
    have hp : Before x (u ++ w) i H := by
      cases w with
      | nil => simpa using he i hi
      | cons a w =>
        have h₀ : x i + effect u i < H := by
          simpa using hb [] a w rfl
        exact hb.join ((he _ hi).no_hit h₀)
    rw [Pi.add_apply,add_assoc,← effect_append] at hh
    exact h.late _ _ (List.append_assoc ..).symm _ hi hp hh

theorem Sections.realize (h : Sections G b H (R+Q) p q S x y u v)
    (ht : Forced G tag) (he : Allowed tag f S x u H Q)
    (hi : I ⊆ S) (hh : ∀ i ∈ I, Reaches x u i H) :
    Meets S I y b R (perform tag f v) := by
  induction h generalizing I with
  | @tail p q S x y u v hu hv hn hl hb =>
    have he' : Allowed tag f S x (u ++ []) H Q := by simpa using he
    obtain ⟨hs,hg⟩ := funded_before he' hl (fun i hi => before_of_missed (hn i hi))
      (ht _ _ _ _ hv hu)
    refine ⟨hs,fun i hm => ?_,fun i hm => (hn _ (hi hm) (hh i hm)).elim⟩
    rw [hg i hm];exact hb i hm
  | @step p q r S x y u v w t U _ hs hu hv ha hn hl hb htail ih =>
    obtain ⟨hl',hz⟩ := funded_before he hl ha (ht _ _ _ _ hv hu)
    have rem := ih (he.tail Finset.sdiff_subset hn) (I := I ∩ (S \ U)) Finset.inter_subset_right
      (fun i hm => (hh i (Finset.mem_inter.mp hm).1).later (hn _ (Finset.mem_inter.mp hm).2))
    have pay (i) (hm : i ∈ U) :
        Legal {i} (y + effect v) (perform tag f t) ∧
        (R : ℤ) + max 0 (b i) ≤ (y + effect v) i + effect (perform tag f t) i := by
      apply funded_after (he.from_cut ha) (hs hm) (ht _ _ _ _ htail.walk htail.old_walk)
      simpa only [Int.natCast_add] using hb _ hm
    have hm : Meets S I (y + effect v) b R (perform tag f t) := by
      constructor
      · intro a c e i hi
        by_cases hm : i ∈ U
        · exact (pay i hm).1 _ _ e i (Finset.mem_singleton_self _)
        · exact rem.legal _ _ e _ (Finset.mem_sdiff.mpr ⟨hi,hm⟩)
      · intro i hi
        by_cases hm : i ∈ U
        · have := (pay i hm).2;omega
        · exact rem.small _ (Finset.mem_sdiff.mpr ⟨hi,hm⟩)
      · intro i h₀
        by_cases hm : i ∈ U
        · have := (pay i hm).2;omega
        · exact rem.large _ (Finset.mem_inter.mpr ⟨h₀,Finset.mem_sdiff.mpr ⟨hi h₀,hm⟩⟩)
    rw [perform_append]
    exact (hm.mono hi (y := y + effect (perform tag f v))
      (fun i hi => by rw [Pi.add_apply,Pi.add_apply,hz i hi])).before hl'

end VASS.Ordinary.Travel
