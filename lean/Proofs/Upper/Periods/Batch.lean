import Proofs.Upper.Periods.Keys

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : List (Arc d)}
variable {cs ds : List (List (Arc d))} {z₁ z₂ z₃ : Row d}
variable {bs : List (List (List (Arc d)))} {e : Arc d}

open Linear

def scheduleCost (B : ℕ) := B*B+B+B + (2*(B*B*B)+1)^B * batchCost B

theorem aggregate (ha : Walk G p a p) (hl : G.length ≤ B) (hv : BoundUpdates G B)
    (hd : d ≤ B) (hm : a.length ≤ B) (hc : Batch G a B cs)
    (hb : ∀ t ∈ bs, Batch G a B t ∧ Multiple G a p B t ∧ Linear.Aligned f (effect t.flatten))
    (he : ∀ i, f i = effect a i + effect cs.flatten i + (bs.map fun t => effect t.flatten i).sum) :
    ∃ u k, k ≤ scheduleCost B ∧ Schedule G f p a p u k ∧ effect u = f := by
  classical
  let s := (bs.map fun t => effect t.flatten).toFinset
  have hs : ∀ v ∈ s, Available G a p B f v := by
    intro v h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨h₁,h₂,h₃⟩ := hb _ ht
    exact ⟨t,h₁,h₂,h₃,rfl⟩
  have hbound : ∀ v ∈ s, ∀ i, (v i).natAbs ≤ B*B*B := by
    intro v h
    obtain ⟨t,ht,_,_,rfl⟩ := hs v h
    exact ht.bound hl hv
  have hcard := (row_card hbound).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hd)
  obtain ⟨n,hen⟩ := collect (bs := bs) (s := s) (fun t h =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,h,rfl⟩))
  obtain ⟨v,hv',hev⟩ := (Schedule.plain ha f).literals (cs := cs) hc.2
  obtain ⟨u,k,hu,hk,heu⟩ := hv'.all hl s hs n
  refine ⟨u,k,hk.trans (Nat.add_le_add ?_ (Nat.mul_le_mul_right _ hcard)),hu,?_⟩
  · exact Nat.add_le_add (Nat.add_le_add ((Usable.length hc.2 hl).trans
      (Nat.mul_le_mul_right _ hc.1)) hc.1) hm
  · funext i
    rw [heu,hev,he,hen]

end VASS.Ordinary.Raw.Plane
