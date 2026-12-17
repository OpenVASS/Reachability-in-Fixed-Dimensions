import Proofs.Upper.Junction.Split

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : Arc d}

def piece (G : List (Arc d)) (x : Config d) (Q M : ℕ) (y : Config d) (_ : Unit) (z : Config d) :=
  Located G x y ∧ (y = x ∨ Junction G Q y) ∧ y.pc ∈ (G.map Arc.src).toFinset ∧ Flat G y z M

def Covers (G : List (Arc d)) (B M : ℕ) :=
  ∀ {y z : Config d} {w : List (Arc d)} {i : Fin d},
    Run G y w z → ReachControl G z.pc y.pc → Live G i → y.stock i < B →
    Strip G y w i B → Flat G y z M

theorem start_address (hw : Run G x w y) (hn : w ≠ []) : x.pc ∈ (G.map Arc.src).toFinset := by
  cases hw with
  | nil => contradiction
  | cons ha hf _ => exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,ha,hf.1.symm⟩)

theorem pieces (hc : Covers G B M) (hv : BoundUpdates G L) (hw : Run G y w z)
    (hs : Shallow G B y w) (hr : ReachControl G z.pc y.pc)
    (hy : Located G x y) (hj : y = x ∨ Junction G (B+L) y) :
    ∃ l, Trace (piece G x (B+L) M) y l z := by
  induction w using WellFounded.induction (measure (List.length (α := Arc d))).wf
      generalizing y z with
  | h w ih =>
    by_cases hn : w = []
    · subst w;cases hw;exact ⟨[],.nil _⟩
    obtain ⟨i,hi,hb⟩ := hs.initial hn
    rcases alternative hv hw hs hi hb with h|⟨u,v,t,rfl,hu,hv',h₁,h₂⟩
    · exact ⟨[()],.cons ⟨hy,hj,start_address hw hn,hc hw hr hi hb h⟩ (.nil _)⟩
    have h₃ := hw.cut_unique h₁
    have h₄ := ReachControl.trans (show ReachControl G t.pc z.pc from ⟨_,h₃.walk⟩) hr
    have h₅ := hr.trans (show ReachControl G y.pc t.pc from ⟨_,h₁.walk⟩)
    obtain ⟨a,ha⟩ := ih u (by
      change u.length < (u ++ v).length
      rw [List.length_append]
      exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hv')) h₁ hs.left h₄ hy hj
    obtain ⟨b,hb⟩ := ih v (by
      change v.length < (u ++ v).length
      rw [List.length_append]
      exact Nat.lt_add_of_pos_left (List.length_pos_iff.mpr hu)) h₃ (hs.right h₁) h₅ (hy.next h₁ h₄) (.inr h₂)
    exact ⟨_,ha.append hb⟩

end VASS.Ordinary.Raw.Plane
