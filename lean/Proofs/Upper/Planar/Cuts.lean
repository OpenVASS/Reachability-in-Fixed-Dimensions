import Proofs.Upper.DeepLoops.Theorem
import Proofs.Upper.Junction.Theorem

/-! Only the sources of actual steps are considered. This permits a
deep endpoint after a final shallow stretch, and guarantees a letter
to consume even when a deep loop is empty. -/

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : Arc d}

theorem low_iff : Low G B x ↔ ¬Deep G B x := by
  unfold Low Deep
  push Not
  rfl

theorem first_deep (G : List (Arc d)) (x : Config d) (w : List (Arc d)) (B : ℕ) :
    Shallow G B x w ∨
      ∃ u v z, w = u ++ v ∧ v ≠ [] ∧ Run G x u z ∧ Shallow G B x u ∧ Deep G B z := by
  classical
  by_cases h : Shallow G B x w
  · exact .inl h
  right
  unfold Shallow at h
  simp only [low_iff] at h
  push Not at h
  let P (n : ℕ) := ∃ u v z, w = u ++ v ∧ v ≠ [] ∧ Run G x u z ∧ Deep G B z ∧
    u.length = n
  have ht : ∃ n, P n := by
    obtain ⟨u,v,z,e,hv,hu,hz⟩ := h
    exact ⟨_,u,v,z,e,hv,hu,hz,rfl⟩
  obtain ⟨u,v,z,e,hv,hu,hz,hl⟩ := Nat.find_spec ht
  refine ⟨u,v,z,e,hv,hu,?_,hz⟩
  rintro s t r rfl hn hr
  rw [low_iff]
  intro hd
  have hh := Nat.find_min' ht (m := s.length) ⟨s,t ++ v,r,by rwa [← List.append_assoc],
    fun g => hn (List.append_eq_nil_iff.mp g).1,hr,hd,rfl⟩
  rw [List.length_append] at hl
  have := List.length_pos_iff.mpr hn
  omega

def Eligible (G : List (Arc d)) (B : ℕ) (x : Config d) (w : List (Arc d)) (s : Finset ℕ) :=
  ∀ u v y, w = u ++ v → v ≠ [] → Run G x u y → Deep G B y → y.pc ∈ s

theorem last_at (hw : Run G x w y) (hn : w ≠ []) (hx : Deep G B x)
    {s : Finset ℕ} (hs : Eligible G B x w s) :
    ∃ u a v z t, Run G x u z ∧ Deep G B z ∧ x.pc = z.pc ∧
      a ∈ G ∧ a.Fires z t ∧ Run G t v y ∧ Eligible G B t v (s.erase x.pc) := by
  classical
  let P (n : ℕ) := ∃ u v z, w = u ++ v ∧ v ≠ [] ∧ Run G x u z ∧ Deep G B z ∧
    x.pc = z.pc ∧ v.length = n
  have ht : ∃ n, P n := ⟨_,[],w,x,rfl,hn,.nil _,hx,rfl,rfl⟩
  obtain ⟨u,v,z,e,hv,hu,hz,hp,hl⟩ := Nat.find_spec ht
  have h := hw
  rw [e] at h
  cases h.cut_unique hu with
  | nil => contradiction
  | @cons _ t _ a v ha hf hr =>
    refine ⟨u,a,v,z,t,hu,hz,hp,ha,hf,hr,?_⟩
    rintro b c r rfl hc hb hd
    have eq : w = (u ++ a :: b) ++ c := by rw [List.append_assoc];exact e
    have hh : Run G x (u ++ a :: b) r := hu.append (.cons ha hf hb)
    refine Finset.mem_erase.mpr ⟨?_,hs _ _ _ eq hc hh hd⟩
    intro hp'
    have hm := Nat.find_min' ht (m := c.length) ⟨_,_,_,eq,hc,hh,hd,hp'.symm,rfl⟩
    rw [List.length_cons,List.length_append] at hl
    omega

end VASS.Ordinary.Raw.Plane
