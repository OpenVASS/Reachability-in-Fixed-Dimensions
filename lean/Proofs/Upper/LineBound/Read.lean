import Proofs.Upper.LineBound.Counted
import Proofs.Upper.LineBound.Compact

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q N D E R : ℕ} {G H W w u v : List (Arc d)}
    {x y z : Config d} {i j l : Fin d} {J : Journey d} {f : Row d}
    {r m n M k : ℕ} {a c : List (Arc d)}
    {cs ds : List (List (Arc d))} {bs : List (List (List (Arc d)))} {e : Arc d}

open Linear

theorem Counted.compact (h : Counted G f p a q w k t)
    (hu : Walk G x.pc u p) (hw : Run G x (u ++ w) y)
    (hl : u.length+k ≤ B) (hv : BoundUpdates G B) (hb : Line.dataSize B ≤ 2^N)
    (hN : 0 < N) (hd : d ≤ N) : Compact G x y ((t+1)*N) R := by
  induction h generalizing u x with
  | nil =>
    rw [List.append_nil] at hw
    rw [zero_add,one_mul]
    apply Compact.word hw hd hN hv
    apply le_trans _ (hb.trans (Chain.Gap.exp_mono (Nat.le_add_left N R)))
    unfold Line.dataSize
    have := Nat.mul_le_mul_right B (show u.length ≤ B by omega)
    rw [mul_assoc];omega
  | @edge e a q w k t he _ ih =>
    apply ih (hu.append (.single he)) (by simpa using hw)
    rw [List.length_append,List.length_singleton];omega
  | @loop p a q w k t c n m hc hg _ ih =>
    rcases hg with ⟨rfl,rfl⟩|⟨_,rfl⟩
    · rw [zero_add]
      apply ih (hu.append (hc.copies 1)) (by rwa [List.append_assoc])
      rw [List.length_append,copies_length,one_mul];omega
    · rw [← List.append_assoc] at hw
      obtain ⟨z,hz,hy⟩ := hw.cut
      have hp := Line.finish_unique (hu.append (hc.copies n)) hz.walk
      have hs : Line.shape G x.pc z.pc B u c [] :=
        ⟨by simp only [List.length_nil];omega,p,hu,hc,by rw [hp];exact .nil _⟩
      have hh : Compact G x z N R :=
        Compact.shape hN hd hv hs hb (n := n) (by simpa using hz)
      have ht := ih (u := []) (x := z) (by rw [hp];exact .nil _) hy
        (by simp only [List.length_nil];omega)
      exact (hh.join ht).enlarge (by rw [add_assoc 1 t 1,add_mul 1,one_mul])

end VASS.Ordinary.Raw.Plane
