import Proofs.Upper.Entrance.Call

/-! Use one smaller problem on the prefix with the last guard stored,
and a second smaller problem after the edge with all early large sites
ignored. All thresholds are fixed at the maximum request. -/

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g : List (Arc d)} {cs : List (List (Arc d))}
variable {K R T l z : ℕ} {I J : Finset (Fin d)} {b f g₁ g₂ : Row d}
variable {N O W : ℕ}
variable {P : Limits}

namespace Limits

theorem split_call (ih : P.Handles d l z n)
    (hl : G.length ≤ N) (hv : BoundUpdates G N) (hn : Native G l z)
    (hs : S.card ≤ n+1) (hx : ∀ i ∈ S, x i ≤ X) (hb : ∀ i ∈ S, b i ≤ N)
    (h : Comparison G p q S I x b ((u ++ [a]) ++ v) ((P.next d l z).peak N X))
    (hi : i ∈ S) (he : Below {i} x u (first d l z N))
    (hu : U ⊆ S) (hne : U.Nonempty)
    (hh : ∀ j ∈ U, Reaches x u j (P.middle d l z N X))
    (hy : Below (S \ U) x (u ++ [a]) (P.entrance d l z N X)) :
    (P.next d l z).Answer G p q N S I x b := by
  let Y := P.entrance d l z N X
  obtain ⟨s,hw,hw'⟩ := h.walk.cut
  obtain ⟨r,hw'',ha⟩ := hw.cut
  obtain ⟨h₁,h₂⟩ := legal_cut (legal_cut h.legal).1
  have hp : Comparison G p r S U x (clip (x + effect u) (P.extra N + (1+N))) u
      (P.middle d l z N X) :=
    ⟨hw'',h₁,fun _ _ => min_le_left ..,hu,hh⟩
  have hsize : P.need N ≤ 2^(P.larger d l z N) :=
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by unfold larger;omega))
  obtain ⟨f,hf⟩ := stored_call ih hl hv hn hs hx (fun _ _ =>
    (min_le_right ..).trans (Int.ofNat_le.mpr (by unfold larger;omega))) hp hsize hi he
  have hf' := h.after hw' Finset.sdiff_subset hy (by dsimp only [next];omega)
  have hcard : (S \ U).card ≤ n := by
    have := Finset.card_sdiff_add_card_eq_card hu
    have := Finset.card_pos.mpr hne
    omega
  obtain ⟨g,hg⟩ := ih _ _ _ _ Y _ _ _ _ v hl hv hn hcard hy.exit
    (fun _ hm => hb _ (Finset.mem_sdiff.mp hm).1)
    (hf'.mono (by dsimp only [next,Y];omega))
  have hy' : x + effect (u ++ [a]) = x + effect u + effect [a] := by
    ext i
    rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,effect_append,add_assoc]
  rw [hy'] at hg
  have hm : I ⊆ U ∪ I ∩ (S \ U) := by
    intro j hj
    by_cases h₀ : j ∈ U
    · exact Finset.mem_union_left _ h₀
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨hj,Finset.mem_sdiff.mpr ⟨h.inside hj,h₀⟩⟩)
  have ht : effort [a] ≤ 1+N := by simpa using effort_le ha.subset hv
  have hd := paste G p q r s _ _ _ _ _ _ _ S I U _ x _ b _ _ [a]
    hu Finset.inter_subset_right hm hb ha h₂ ht hf hg
  exact ⟨_,hd.mono h.inside le_rfl (Nat.le_add_left ..) (Nat.le_add_left ..)⟩

end Limits
end VASS.Ordinary.Travel
