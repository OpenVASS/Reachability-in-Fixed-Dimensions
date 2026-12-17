import Statements.Actions
import Proofs.Upper.FirstHit.Induction

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g : List (Arc d)} {cs : List (List (Arc d))}
variable {K P R T l z : ℕ} {I J : Finset (Fin d)} {b g₁ g₂ : Row d}
variable {H N O W : ℕ}
variable {s : ℕ} {b' : Row d}
variable {tag : Arc d → Bool} {f : Arc d → List (Arc d)} {Q : ℕ}


theorem filter_split (he : w.filter tag = u ++ v) :
    ∃ s t, w = s ++ t ∧ s.filter tag = u ∧ t.filter tag = v := by
  induction w generalizing u with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he.symm
    exact ⟨[],[],rfl,rfl,rfl⟩
  | cons a w ih =>
    cases u with
    | nil => exact ⟨[],a::w,rfl,rfl,he⟩
    | cons b u =>
      rw [List.filter_cons] at he
      split at he
      next ha =>
        obtain ⟨rfl,h⟩ := List.cons.inj he
        obtain ⟨s,t,rfl,hs,ht⟩ := ih h
        exact ⟨a::s,t,rfl,by simp [ha,hs],ht⟩
      next ha =>
        obtain ⟨s,t,rfl,hs,ht⟩ := ih he
        exact ⟨a::s,t,rfl,by simp [ha,hs],ht⟩

theorem Allowed.local_word (h : Allowed tag f S x (u ++ v) H Q)
    (hi : i ∈ S) (hb : Before x u i H) :
    ∀ a ∈ u.filter tag, Funded f i a := by
  intro a ha
  obtain ⟨ha,ht⟩ := List.mem_filter.mp ha
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp ha
  refine h.early s a (t ++ v) (by simp) ht i hi ?_
  apply hb.left.no_hit
  exact hb _ _ _ rfl

theorem Allowed.tail (h : Allowed tag f S x (u ++ v) H Q)
    (hs : F ⊆ S) (he : ∀ i ∈ F, ¬Reaches x u i H) :
    Allowed tag f F (x + effect u) v H Q := by
  constructor
  · rintro w a t rfl ha i hi hn
    apply h.early (u ++ w) a t (List.append_assoc ..).symm ha i (hs hi)
    exact fun hh => hn (hh.later (he i hi))
  · rintro w t rfl i hi hb hh
    rw [Pi.add_apply,add_assoc,← effect_append] at hh
    exact h.late (u ++ w) t (List.append_assoc ..).symm i (hs hi)
      (hb.join (he i hi)) hh

theorem Allowed.divide (h : Allowed tag f S x w H Q) (hi : i ∈ S)
    (he : v.filter tag = w.filter tag) :
    ∃ s t, v = s ++ t ∧ (∀ a ∈ s.filter tag, Funded f i a) ∧
      Protected {i} Q (insertions tag f t) := by
  by_cases ht : Reaches x w i H
  · obtain ⟨u,z,U,rfl,hne,hu,hb,hr,_⟩ := earliest
      (S := {i}) (x := x) (w := w) (Z := H) ⟨i,Finset.mem_singleton_self _,ht⟩
    obtain ⟨j,hj⟩ := hne
    obtain rfl := Finset.mem_singleton.mp (hu hj)
    have hb' := hb _ (hu hj)
    have hg := le_of_not_gt fun e => hb'.no_hit e (hr _ hj)
    rw [List.filter_append] at he
    obtain ⟨s,t,hv,hs,hz⟩ := filter_split he
    refine ⟨s,t,hv,?_,?_⟩
    · rw [hs];exact h.local_word hi hb'
    · unfold insertions
      rw [hz]
      exact h.late u z rfl _ hi hb' hg
  · refine ⟨v,[],(List.append_nil _).symm,?_,?_⟩
    · rw [he]
      exact (show Allowed tag f S x (w ++ []) H Q by simpa using h).local_word hi (before_of_missed ht)
    · exact protected_effort (Nat.zero_le _)

end VASS.Ordinary.Travel
