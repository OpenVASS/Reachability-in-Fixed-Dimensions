import Proofs.Upper.FirstHit.Prefixes

/-! Take every site crossing the section threshold at its first
attainment. All other sites pass to the next section below that
threshold. The argument works when the first cut is empty. -/

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g : List (Arc d)} {cs : List (List (Arc d))}
variable {K P R T l z : ℕ} {I J : Finset (Fin d)} {b f g₁ g₂ : Row d}
variable {H N O W : ℕ}
variable {s : ℕ} {b' : Row d}


theorem earliest (h : ∃ i ∈ S, Reaches x w i Z) :
    ∃ u v U, w = u ++ v ∧ U.Nonempty ∧ U ⊆ S ∧
      (∀ i ∈ S, Before x u i Z) ∧ (∀ i ∈ U, Reaches x u i Z) ∧
      ∀ i ∈ S \ U, (x + effect u) i < Z := by
  classical
  have he : ∃ n, ∃ u v, w = u ++ v ∧ u.length = n ∧ ∃ i ∈ S, (Z : ℤ) ≤ x i + effect u i := by
    obtain ⟨i,hi,u,v,e,ht⟩ := h
    exact ⟨u.length,u,v,e,rfl,i,hi,ht⟩
  obtain ⟨u,v,e,hn,i,hi,ht⟩ := Nat.find_spec he
  let U := S.filter fun j => (Z : ℤ) ≤ x j + effect u j
  refine ⟨u,v,U,e,⟨i,Finset.mem_filter.mpr ⟨hi,ht⟩⟩,Finset.filter_subset ..,?_,?_,?_⟩
  · intro j hj t a s hu
    apply lt_of_not_ge
    intro hm
    have hl := Nat.find_min' he (m := t.length)
      ⟨t,a::(s ++ v),by rw [e,hu,List.append_assoc];rfl,rfl,j,hj,hm⟩
    rw [hu,List.length_append,List.length_cons] at hn
    omega
  · intro j hj
    exact ⟨u,[],(List.append_nil _).symm,(Finset.mem_filter.mp hj).2⟩
  · intro j hj
    obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hj
    exact lt_of_not_ge fun ht => hn (Finset.mem_filter.mpr ⟨hs,ht⟩)

theorem Relaxed.ordinary (h : Relaxed G p q S I x b w H)
    (he : ∀ i ∈ S, ¬Reaches x w i H) (B : ℕ) :
    Comparison G p q S I x b w B := by
  refine ⟨h.walk,?_,fun i hi => h.small i hi (he i hi),h.inside,?_⟩
  · rintro u v rfl i hi
    exact h.legal u v rfl i hi (before_of_missed (he _ hi)).left
  · intro i hi
    exact (he i (h.inside hi) (h.hits i hi)).elim

end VASS.Ordinary.Travel
