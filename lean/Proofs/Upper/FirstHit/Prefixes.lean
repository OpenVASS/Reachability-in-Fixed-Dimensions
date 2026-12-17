import Statements.FirstHit
import Proofs.Upper.AccessGrowth.Uniform

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g : List (Arc d)} {cs : List (List (Arc d))}
variable {K P R T l z : ℕ} {I J : Finset (Fin d)} {b f g₁ g₂ : Row d}
variable {H N O W : ℕ}
variable {s : ℕ} {b' : Row d}


theorem Before.mono (h : Before x w i A) (he : A ≤ H) : Before x w i H :=
  fun _ _ _ e => (h _ _ _ e).trans_le (Int.ofNat_le.mpr he)

theorem Before.left (h : Before x (u ++ w) i H) : Before x u i H := by
  rintro v a t rfl
  exact h v a (t ++ w) (by simp)

theorem Before.no_hit (h : Before x w i H) (he : x i + effect w i < H) :
    ¬Reaches x w i H := by
  rintro ⟨u,(_|⟨a,v⟩),hw,hu⟩
  · rw [List.append_nil] at hw
    exact he.not_ge (hw ▸ hu)
  · exact (h u a v hw).not_ge hu

theorem before_of_missed (h : ¬Reaches x w i H) : Before x w i H :=
  fun u a v e => lt_of_not_ge fun he => h ⟨u,a::v,e,he⟩

theorem Before.join (h : ¬Reaches x u i H) (he : Before (x + effect u) w i H) :
    Before x (u ++ w) i H := by
  intro a b t e
  rcases List.append_eq_append_iff.mp e with ⟨l,rfl,hl⟩|⟨l,hl,_⟩
  · rw [effect_append,← add_assoc]
    exact he _ _ _ hl
  · exact lt_of_not_ge fun hg => h ⟨_,_,hl,hg⟩

theorem Reaches.early (h : Reaches x u i H) (v : List (Arc d)) :
    Reaches x (u ++ v) i H := by
  obtain ⟨s,t,rfl,he⟩ := h
  exact ⟨_,_,List.append_assoc s t v,he⟩

theorem Reaches.join (h : Reaches (x + effect u) v i H) : Reaches x (u ++ v) i H := by
  obtain ⟨s,t,rfl,he⟩ := h
  exact ⟨u ++ s,t,(List.append_assoc ..).symm,by rw [effect_append,← add_assoc];exact he⟩

theorem Relaxed.part (h : Relaxed G p q S I x b (u ++ v) H)
    (he : ∀ i ∈ S, Before x u i H) : Legal S x u := by
  rintro a t rfl i hi
  exact h.legal a _ (List.append_assoc ..) i hi (he i hi).left

theorem Relaxed.rest (h : Relaxed G p q S I x b (u ++ v) H)
    (hv : Walk G r v q) (hs : F ⊆ S) (he : ∀ i ∈ F, ¬Reaches x u i H) :
    Relaxed G r q F (I ∩ F) (x + effect u) b v H := by
  refine ⟨hv,Finset.inter_subset_right,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hi,hf⟩ := Finset.mem_inter.mp hi
    exact (h.hits _ hi).later (he _ hf)
  · rintro a t rfl i hi ha
    rw [Pi.add_apply,add_assoc,← effect_append]
    exact h.legal _ _ (List.append_assoc ..).symm i (hs hi) (ha.join (he i hi))
  · intro i hi hn
    rw [Pi.add_apply,add_assoc,← effect_append]
    exact h.small _ (hs hi) fun h' => hn (h'.later (he i hi))

end VASS.Ordinary.Travel
