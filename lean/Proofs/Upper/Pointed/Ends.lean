import Proofs.Upper.Planar.Join
import Statements.Pointed

namespace VASS.Ordinary.Raw.Plane

open Linear.Ordered Linear.Grouping

open Rounding Journey
variable {d p q b t L T B Q N D E R : ℕ} {G H W w u v : List (Arc d)}
    {x y z : Config d} {i j l : Fin d} {J : Journey d} {f : Row d}
    {r m n M k : ℕ} {a c : List (Arc d)}
    {cs ds : List (List (Arc d))} {bs : List (List (List (Arc d)))} {e : Arc d}

open Linear

theorem latest_deep (hw : Run G x w y) (hx : Deep G B x) (hn : w ≠ []) :
    ∃ u e v z a, w = u ++ e::v ∧ Run G x u z ∧ Deep G B z ∧ e ∈ G ∧
      e.Fires z a ∧ Run G a v y ∧ Shallow G B a v := by
  classical
  let P (n : ℕ) := ∃ u v z, w = u++v ∧ v ≠ [] ∧ Run G x u z ∧ Deep G B z ∧ v.length = n
  have h : ∃ n, P n := ⟨_,[],w,x,rfl,hn,.nil _,hx,rfl⟩
  obtain ⟨u,v,z,rfl,hv,hu,hz,he⟩ := Nat.find_spec h
  cases hw.cut_unique hu with
  | nil => contradiction
  | @cons z a y e v hg hf hr =>
    refine ⟨u,e,v,z,a,rfl,hu,hz,hg,hf,hr,?_⟩
    rintro r s b rfl hs hb
    rw [low_iff]
    intro hd
    have hl : s.length < Nat.find h := by
      rw [← he,List.length_cons,List.length_append];omega
    exact Nat.find_min h hl ⟨u ++ e::r,s,b,by simp,hs,hu.append (.cons hg hf hb),hd,rfl⟩

theorem Pointed.mono (h : Pointed G L) (hL : L ≤ M) : Pointed G M := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨f,fun i => (hf i).trans hL,fun p w hw => ⟨(h p w hw).1,fun i =>
    ((h p w hw).2 i).trans (mul_le_mul_of_nonneg_right
      (Int.ofNat_le.mpr hL) (h p w hw).1)⟩⟩

end VASS.Ordinary.Raw.Plane
