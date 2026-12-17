import Proofs.Upper.Line.Insert

namespace VASS.Ordinary.Raw.Line

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c a h : List (Arc d)} {cs : List (List (Arc d))}

open Bounds

def fixed (L : ℕ) := (L+1)*(L+1) + (2*(L*L)+1)*(L*L)*L + L

theorem fixed_bound : ∃ b, ∀ L, fixed L ≤ elementary b L := by
  have h := elementary_start (id : ℕ → ℕ)
  have h₂ := Within.const (B := elementaryFamily id) 2
  have hm := h.mul h
  exact (((h.add (.const 1)).mul (h.add (.const 1))).add
    ((((h₂.mul hm).add (.const 1)).mul hm).mul h)).add h

theorem compress (hl : G.length ≤ L) (hv : BoundUpdates G L) (hw : Walk G p w q)
    (i : Fin d) (hb : fixed L ≤ B) :
    ∃ u c v n, shape G p q B u c v ∧ effect (u ++ copies c n ++ v) i = effect w i := by
  obtain ⟨u,cs,hu,hm,hs,hc,he⟩ := track hw hl i G
  have hr (a) (ha : a ∈ cs.map (weight i)) :
      ∃ c, SimpleCycle G c ∧ c ⊆ u ∧ weight i c = a := by
    obtain ⟨c,h,rfl⟩ := List.mem_map.mp ha
    exact ⟨c,(hc _ h).1,fun e h' => hs e (hw.subset ((hc _ h).2 h')) ((hc _ h).2 h'),rfl⟩
  have hs' (a) (ha : a ∈ cs.map (weight i)) : Int.natAbs a ≤ L*L := by
    obtain ⟨c,h,hsub,rfl⟩ := hr _ ha
    exact (effect_bound (hsub.trans hu.subset) i L (fun _ h => hv _ h _)).trans
      (Nat.mul_le_mul_right _ (h.length_le.trans hl))
  obtain ⟨l,a,n,h₁,h₂,h₃,h₄⟩ := scalar _ hs'
  obtain ⟨v,hv,hsub,hg,hf⟩ := fill hu hl i l (fun _ h => hr _ (h₁ h))
  have hlen : v.length+L ≤ B := by
    have hx := hm.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hl))
    exact le_trans (Nat.add_le_add_right (hg.trans (Nat.add_le_add
      (Nat.le_of_succ_le hx) (Nat.mul_le_mul_right _ h₂))) L) hb
  have ht : (∃ c, SimpleCycle G c ∧ c ⊆ v ∧ weight i c = a) ∨ n = 0 := by
    rcases h₃ with h|h
    · obtain ⟨c,hc,hs,he⟩ := hr _ h
      exact .inl ⟨c,hc,hs.trans hsub,he⟩
    · exact .inr h
  obtain ⟨u',c,v',hs,hh⟩ := attach hv hl i a n ht hlen
  exact ⟨u',c,v',n,hs,by rw [hh,he,h₄,hf,add_assoc]⟩

theorem scalar_walk : ScalarWalk := by
  obtain ⟨b,hb⟩ := fixed_bound
  exact ⟨b,fun _ _ _ _ _ i hl hv hw => compress hl hv hw i (hb _)⟩

end VASS.Ordinary.Raw.Line
