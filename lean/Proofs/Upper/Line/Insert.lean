import Proofs.Upper.Line.Track
import Statements.Line

namespace VASS.Ordinary.Raw.Line

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c a h : List (Arc d)} {cs : List (List (Arc d))}

theorem at_cycle (hw : Walk G p w q) (hc : SimpleCycle G c) (hs : c ⊆ w) :
    ∃ u v r, w = u ++ v ∧ Walk G p u r ∧ Walk G r c r ∧ Walk G r v q := by
  obtain ⟨⟨r,hr⟩,hh,_⟩ := hc
  have he : r ∈ w.map Arc.src := by
    cases hr with
    | nil => contradiction
    | cons =>
      exact List.mem_map.mpr ⟨_,hs List.mem_cons_self,rfl⟩
  obtain ⟨u,v,h,hu,hv⟩ := hw.endpoint (List.mem_append_left _ he)
  exact ⟨u,v,r,h,hu,hr,hv⟩

theorem insert (hw : Walk G p w q) (hc : SimpleCycle G c) (hs : c ⊆ w) (i : Fin d) :
    ∃ v, Walk G p v q ∧ w ⊆ v ∧ v.length = w.length+c.length ∧
      effect v i = effect w i + weight i c := by
  obtain ⟨u,v,r,rfl,hu,hr,hv⟩ := at_cycle hw hc hs
  refine ⟨_,(hu.append hr).append hv,?_,?_,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h
  · simp only [List.length_append];omega
  · simp only [weight,effect_append];omega

theorem fill (hw : Walk G p w q) (hl : G.length ≤ L) (i : Fin d) (l : List ℤ)
    (hc : ∀ a ∈ l, ∃ c, SimpleCycle G c ∧ c ⊆ w ∧ weight i c = a) :
    ∃ v, Walk G p v q ∧ w ⊆ v ∧ v.length ≤ w.length+l.length*L ∧
      effect v i = effect w i + l.sum := by
  induction l with
  | nil => exact ⟨_,hw,List.Subset.refl _,by simp,by simp⟩
  | cons a l ih =>
    obtain ⟨c,h,hc',rfl⟩ := hc a List.mem_cons_self
    obtain ⟨u,hu,hs,he,hm⟩ := ih (fun _ h => hc _ (List.mem_cons_of_mem _ h))
    obtain ⟨v,hv,h₁,h₂,h₃⟩ := insert hu h (hc'.trans hs) i
    refine ⟨v,hv,hs.trans h₁,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul]
      have := h.length_le
      omega
    · rw [List.sum_cons];omega

theorem attach (hw : Walk G p w q) (hl : G.length ≤ L) (i : Fin d) (a : ℤ) (n : ℕ)
    (hc : (∃ c, SimpleCycle G c ∧ c ⊆ w ∧ weight i c = a) ∨ n = 0)
    (hb : w.length+L ≤ B) :
    ∃ u c v, shape G p q B u c v ∧
      effect (u ++ copies c n ++ v) i = effect w i + n*a := by
  rcases hc with ⟨c,hc,hs,rfl⟩|rfl
  · obtain ⟨u,v,r,rfl,hu,hr,hv⟩ := at_cycle hw hc hs
    refine ⟨u,c,v,⟨?_,r,hu,hr,hv⟩,?_⟩
    · rw [List.length_append] at hb
      have := hc.length_le
      omega
    · simp only [weight,effect_append,effect_copies];omega
  · exact ⟨w,[],[],⟨by simp;omega,q,hw,.nil _,.nil _⟩,by simp⟩

end VASS.Ordinary.Raw.Line
