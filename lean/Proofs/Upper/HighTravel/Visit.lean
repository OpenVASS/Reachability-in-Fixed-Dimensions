import Proofs.Upper.HighTravel.Prepend

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g b : List (Arc d)} {cs : List (List (Arc d))}
variable {K P R T l z : ℕ} {I J : Finset (Fin d)} {f g₁ g₂ : Row d}


theorem High.done (G : List (Arc d)) (q : ℕ) (S : Finset (Fin d)) (T K A : ℕ) :
    High G q q S ∅ 0 T K A := by
  refine ⟨.zero ..,by simp,?_⟩
  intro R _
  exact ⟨[],.nil _,protected_effort (Nat.zero_le _),
    (Meter.fixed (w := []) (Nat.zero_le A) R).mono (Nat.zero_le _) le_rfl⟩

theorem Supply.mono (h : Supply G p C U cs) (hs : G ⊆ H) : Supply H p C U cs := by
  refine ⟨?_,h.2⟩
  intro w hw
  obtain ⟨hz,q,hq,ht⟩ := h.1 w hw
  exact ⟨hz,q,same_mono hs hq,ht.mono hs⟩

theorem round_mono (hm : k ≤ m) : roundCost L V k M n ≤ roundCost L V m M n :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm))

theorem slope_le (S : Finset (Fin d)) (M : ℕ) : slope M S.card ≤ slope M d :=
  slope_mono M ((Finset.card_le_univ _).trans (Fintype.card_fin _).le)

theorem attach_visit (hl : G.length ≤ L) (hv : BoundUpdates G V) (hn : Native G l z)
    (hu : U ⊆ S) (hs : Supply G p (S \ U) U cs)
    (hb : cs.flatten.length + cs.length ≤ nativeSize d l z)
    (hw : Walk G p w q) (he : effort w ≤ L*(1+V)+(1+V)) (hi : I ⊆ S \ U)
    (h : High G q r (S \ U) I x T (slope (listBudget d l z) (S \ U).card) A) :
    ∃ y, High G p r S (U ∪ I) y T (slope (listBudget d l z) S.card)
      (visitCost d L V l z T + A) := by
  have hh := h.before hw he
  by_cases h₀ : U = ∅
  · subst U
    rw [Finset.sdiff_empty] at hh
    rw [Finset.empty_union]
    exact ⟨x,hh.mono le_rfl (by unfold visitCost;dsimp;omega)⟩
  let M := listBudget d l z
  let n := Nat.size ((1+routeSlope d l z)*T)
  have hm : 0 < M := Nat.add_pos_left Nat.one_pos _
  have ht : effort cs.flatten ≤ M := (hn.effort hs).trans
    ((Nat.mul_le_mul_right _ (show cs.flatten.length ≤ nativeSize d l z by omega)).trans
      (Nat.le_add_left ..))
  have h₁ : (1+slope M (S \ U).card)*T < 2^n :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_left (slope_le _ _) _))
      (Nat.lt_size_self _)
  have ha := hh.prepend hi hu hl hv hs hm ht h₁
  refine ⟨_,ha.mono ?_ ?_⟩
  · change slope M ((S \ U).card + 1) ≤ slope M S.card
    apply slope_mono
    have := Finset.card_sdiff_add_card_eq_card hu
    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h₀)
    omega
  · have hr := round_mono (L := L) (V := V) (M := M) (n := n)
      (show cs.length ≤ nativeSize d l z by omega)
    change (M+roundCost L V cs.length M n)+(L*(1+V)+(1+V)+A) ≤
      (M+roundCost L V (nativeSize d l z) M n+L*(1+V)+(1+V))+A
    omega

end VASS.Ordinary.Travel
