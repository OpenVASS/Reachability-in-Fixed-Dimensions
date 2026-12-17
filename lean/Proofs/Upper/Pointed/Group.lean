import Proofs.Upper.Junction.Split

namespace VASS.Ordinary.Raw.Plane

open Linear.Ordered Linear.Grouping

open Rounding Journey
variable {d p q b t L T B Q N D E R : ℕ} {G H W w u v : List (Arc d)}
    {x y z : Config d} {i j l : Fin d} {J : Journey d} {f : Row d}
    {r m n M k : ℕ} {a c : List (Arc d)}
    {cs ds : List (List (Arc d))} {bs : List (List (List (Arc d)))} {e : Arc d}

open Linear

def PairAt (G : List (Arc d)) (T : ℕ) (z : Config d) (i j : Fin d) :=
  Live G i ∧ Live G j ∧ ¬Parallel G i j ∧ z.stock i ≤ T ∧ z.stock j ≤ T

def Interior (G : List (Arc d)) (T : ℕ) (x : Config d) (w : List (Arc d))
    (S : Finset (Fin d × Fin d)) :=
  ∀ u v z, w = u++v → u ≠ [] → v ≠ [] → Run G x u z →
    ∀ i j, PairAt G T z i j → (i,j) ∈ S

theorem earliest_break (h : Break G T x w) :
    ∃ u v z i j, w = u++v ∧ u ≠ [] ∧ v ≠ [] ∧ Run G x u z ∧
      PairAt G T z i j ∧ ¬Break G T x u := by
  classical
  let P (n : ℕ) := ∃ u v z, w = u++v ∧ u ≠ [] ∧ v ≠ [] ∧ Run G x u z ∧
      Junction G T z ∧ u.length = n
  have ht : ∃ n, P n := by
    obtain ⟨u,v,z,e,h₁,h₂,h₃,h₄⟩ := h
    exact ⟨_,u,v,z,e,h₁,h₂,h₃,h₄,rfl⟩
  obtain ⟨u,v,z,e,h₁,h₂,h₃,⟨i,j,h₄⟩,h₅⟩ := Nat.find_spec ht
  refine ⟨u,v,z,i,j,e,h₁,h₂,h₃,h₄,?_⟩
  rintro ⟨a,b,y,rfl,ha,hb,hr,hh⟩
  have he : a.length < Nat.find ht := by
    rw [← h₅,List.length_append]
    exact Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil hb)
  exact Nat.find_min ht he ⟨a,b++v,y,by simp [e],ha,by simp [hb],hr,hh,rfl⟩

theorem last_pair {S : Finset (Fin d × Fin d)} (h : Interior G T x w S)
    (e : w = u++v) (hu : u ≠ []) (hv : v ≠ []) (hr : Run G x u z)
    (hp : PairAt G T z i j) :
    ∃ c a y, v = c++a ∧ Run G z c y ∧ PairAt G T y i j ∧
      Interior G T y a (S.erase (i,j)) := by
  classical
  let P (n : ℕ) := ∃ c a y, v = c++a ∧ a ≠ [] ∧ Run G z c y ∧
      PairAt G T y i j ∧ a.length = n
  have ht : ∃ n, P n := ⟨_,[],v,z,rfl,hv,.nil _,hp,rfl⟩
  obtain ⟨c,a,y,hv',_,hc,hy,hl⟩ := Nat.find_spec ht
  refine ⟨c,a,y,hv',hc,hy,?_⟩
  rintro b g t rfl hb hg ht' j' k' hpair
  refine Finset.mem_erase.mpr ⟨?_,h (u++c++b) g t (by simp [e,hv']) (by simp [hu]) hg
    ((hr.append hc).append ht') _ _ hpair⟩
  rintro he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have hlt : g.length < Nat.find ht := by
    rw [← hl,List.length_append]
    exact Nat.lt_add_of_pos_left (List.length_pos_of_ne_nil hb)
  exact Nat.find_min ht hlt ⟨c++b,g,t,by simp [hv'],hg,hc.append ht',hpair,rfl⟩

end VASS.Ordinary.Raw.Plane
