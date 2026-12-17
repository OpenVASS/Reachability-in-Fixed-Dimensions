import Proofs.Upper.Aligned.Theorem
import Proofs.Upper.Line.Insert

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : List (Arc d)}
variable {cs ds : List (List (Arc d))} {z₁ z₂ z₃ : Row d}

def Usable (G a : List (Arc d)) (cs : List (List (Arc d))) :=
  ∀ c ∈ cs, SimpleCycle G c ∧ c ⊆ a

theorem Usable.mono (h : Usable G a cs) (he : ds ⊆ cs) : Usable G a ds :=
  fun _ hm => h _ (he hm)

theorem Usable.append (h : Usable G a cs) (g : Usable G a ds) : Usable G a (cs ++ ds) := by
  intro c hc
  exact (List.mem_append.mp hc).elim (h c) (g c)

theorem Usable.length (h : Usable G a cs) (hl : G.length ≤ L) :
    cs.flatten.length ≤ cs.length*L :=
  length_flatten (fun _ hc => (h _ hc).1.length_le.trans hl)

theorem realize (hw : Walk G p w q) (hs : a ⊆ w) (h : Usable G a cs) :
    ∃ v, Walk G p v q ∧ w ⊆ v ∧ v.length = w.length+cs.flatten.length ∧
      ∀ i, effect v i = effect w i + effect cs.flatten i := by
  induction cs with
  | nil => exact ⟨w,hw,List.Subset.refl _,by simp,by simp⟩
  | cons c cs ih =>
    obtain ⟨t,ht,hu,hm,he⟩ := ih (h.mono (fun _ e => List.mem_cons_of_mem _ e))
    obtain ⟨hc,hc'⟩ := h c List.mem_cons_self
    obtain ⟨u,v,r,rfl,hu',hr,hv⟩ := Line.at_cycle ht hc (hc'.trans (hs.trans hu))
    refine ⟨_,(hu'.append hr).append hv,?_,?_,?_⟩
    · intro e h
      rcases List.mem_append.mp (hu h) with h|h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
    · simp only [List.length_append,List.flatten_cons] at hm ⊢
      omega
    · intro i
      have := he i
      simp only [effect_append,List.flatten_cons] at this ⊢
      omega

end VASS.Ordinary.Raw.Plane
