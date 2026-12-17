import Proofs.Upper.Entrance.Branch

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g : List (Arc d)} {cs : List (List (Arc d))}
variable {K R T l z : ℕ} {I J : Finset (Fin d)} {b f g₁ g₂ : Row d}
variable {N O W : ℕ}
variable {P : Limits}

namespace Limits

theorem base (d l z : ℕ) : (levels d l z 0).Handles d l z 0 := by
  intro G p q N X S I x b w hl hv _ hs _ _ h
  have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
  have hi : I = ∅ := Finset.subset_empty.mp (he ▸ h.inside)
  subst S I
  obtain ⟨u,hu,ht⟩ := short_effort (G := G) ⟨_,h.walk⟩ hl hv
  exact ⟨0,.zero ..,fun R _ => ⟨u,hu,⟨by simp [Legal],by simp,by simp⟩,Meter.fixed ht R⟩⟩

theorem advance (ih : P.Handles d l z n) : (P.next d l z).Handles d l z (n+1) := by
  classical
  intro G p q N X S I x b w hl hv hn hs hx hb h
  by_cases hall : ∀ i ∈ S, Reaches x w i (first d l z N)
  · rcases last_needed hall with h₀ | ⟨u,a,v,i,rfl,hi,he,hh⟩
    · refine common_call (u := []) (v := w) hl hv hn hb h ?_ h₀
      intro u v e i hi
      obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp e.symm
      rw [effect_nil,add_zero]
      exact (hx _ hi).trans (Int.ofNat_le.mpr (Nat.le_add_left ..))
    let U := S.filter fun j => Reaches x u j (P.middle d l z N X)
    have ha : a ∈ G := h.walk.subset (List.mem_append_left _ (List.mem_append_right _ (by simp)))
    have hu : U ⊆ S := Finset.filter_subset ..
    have ht : Below (S \ U) x u (P.middle d l z N X) := by
      intro s t e j hj
      obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
      have hmiss : ¬ Reaches x u j (P.middle d l z N X) :=
        fun hm => hn (Finset.mem_filter.mpr ⟨hj,hm⟩)
      exact missed hmiss s t e j (Finset.mem_singleton_self j)
    have hy : Below (S \ U) x (u ++ [a]) (P.entrance d l z N X) :=
      (ht.single (hv _ ha)).mono (Finset.Subset.refl _) (Nat.le_add_right ..)
    rcases U.eq_empty_or_nonempty with h₀|hne
    · rw [h₀,Finset.sdiff_empty] at hy
      exact common_call hl hv hn hb h hy hh
    · exact split_call ih hl hv hn hs hx hb h hi he hu hne
        (fun _ hm => (Finset.mem_filter.mp hm).2) hy
  · push Not at hall
    obtain ⟨i,hi,he⟩ := hall
    exact missed_call ih hl hv hn hs hx hb h hi he

theorem handles (d l z n : ℕ) : (levels d l z n).Handles d l z n := by
  induction n with
  | zero => exact base d l z
  | succ _ ih => exact advance ih

end Limits

theorem small_entrance : SmallEntrance := fun d l z => Limits.handles d l z d

end VASS.Ordinary.Travel
