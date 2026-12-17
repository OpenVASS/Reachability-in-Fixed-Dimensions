import Proofs.Upper.Entrance.Deep

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g : List (Arc d)} {cs : List (List (Arc d))}
variable {K R T l z : ℕ} {I J : Finset (Fin d)} {b f g₁ g₂ : Row d}
variable {N O W : ℕ}
variable {P : Limits}


namespace Limits

def Answer (P : Limits) (G : List (Arc d)) (p q N : ℕ)
    (S I : Finset (Fin d)) (x b : Row d) :=
  ∃ g, Capped G p q S I x b g (2^N) P.factor (P.extra N)

theorem stored_call (ih : P.Handles d l z n)
    (hl : G.length ≤ N) (hv : BoundUpdates G N) (hn : Native G l z)
    (hs : S.card ≤ n+1) (hx : ∀ i ∈ S, x i ≤ X)
    (hb : ∀ i ∈ S, b i ≤ P.larger d l z N)
    (h : Comparison G p q S I x b w (P.middle d l z N X))
    (ht : T ≤ 2^(P.larger d l z N))
    (hi : i ∈ S) (he : Below {i} x w (first d l z N)) :
    ∃ g, Capped G p q S I x b g T P.factor
      (P.extra (P.larger d l z N) + first d l z N) := by
  let Z := first d l z N
  let M := P.larger d l z N
  have hg : i ∉ I := fun hm =>
    he.excludes (Finset.mem_singleton_self i) (by unfold middle;omega) (h.hits _ hm)
  obtain ⟨u,hu,hf⟩ := stored_guard _ _ _ _ _ _ _ _ _ _ _ h hi hg he
  have hl' : (Store.product G (Eliminate.unit i) Z).length ≤ M :=
    (Store.length_bound ..).trans ((Nat.mul_le_mul_right _ hl).trans
      (by unfold M larger Z;omega))
  have hv' : BoundUpdates (Store.product G (Eliminate.unit i) Z) M := by
    intro a ha j
    exact (hv _ (Store.edge_facts ha).1 j).trans (Nat.le_add_left ..)
  have h₁ : (S.erase i).card ≤ n := by rw [Finset.card_erase_of_mem hi];omega
  obtain ⟨g,hg'⟩ := ih _ _ _ M X _ _ _ _ u hl' hv' (native_store _ _ _ _ _ hn)
    h₁ (fun _ h => hx _ (Finset.mem_erase.mp h).2)
    (fun _ h => hb _ (Finset.mem_erase.mp h).2)
    (hu.mono (by unfold middle M;omega))
  exact ⟨g,((hf _ _ _ _ hg').2).mono h.inside ht le_rfl le_rfl⟩

theorem common_call (hl : G.length ≤ N) (hv : BoundUpdates G N) (hn : Native G l z)
    (hb : ∀ i ∈ S, b i ≤ N)
    (h : Comparison G p q S I x b (u ++ v) ((P.next d l z).peak N X))
    (he : Below S x u (P.entrance d l z N X))
    (hs : ∀ i ∈ S, Reaches x u i (first d l z N)) :
    (P.next d l z).Answer G p q N S I x b := by
  obtain ⟨g,hg⟩ := common hl hv hn h hb he (by dsimp only [next];omega)
    (by dsimp only [next];omega) hs
  exact ⟨g,hg.mono h.inside le_rfl (Nat.le_add_right ..) (by dsimp only [next];omega)⟩

theorem missed_call (ih : P.Handles d l z n)
    (hl : G.length ≤ N) (hv : BoundUpdates G N) (hn : Native G l z)
    (hs : S.card ≤ n+1) (hx : ∀ i ∈ S, x i ≤ X) (hb : ∀ i ∈ S, b i ≤ N)
    (h : Comparison G p q S I x b w ((P.next d l z).peak N X))
    (hi : i ∈ S) (he : ¬Reaches x w i (first d l z N)) :
    (P.next d l z).Answer G p q N S I x b := by
  have hN : N ≤ P.larger d l z N := Nat.le_add_left ..
  have h' := h.mono (show P.middle d l z N X ≤ _ by dsimp only [next,entrance];omega)
  obtain ⟨g,hg⟩ := stored_call ih hl hv hn hs hx (fun _ hm => (hb _ hm).trans (Int.ofNat_le.mpr hN))
    h' (Nat.pow_le_pow_right (by decide : 0 < 2) hN) hi (missed he)
  exact ⟨g,hg.mono h.inside le_rfl (by dsimp only [next];omega) (by dsimp only [next];omega)⟩

end Limits
end VASS.Ordinary.Travel
