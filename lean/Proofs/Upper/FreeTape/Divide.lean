import Proofs.Upper.FreeTape.Power
import Proofs.Upper.Approximate.Inventory

namespace VASS.Ordinary.Raw.Reward.Layers.Tape

open Journey Finset
variable {d p q k n b t L H M N X Y K : ℕ} {G E w u v c : List (Arc d)}
    {x y z : Config d} {π : Price d} {i j l : Fin d}
    {A B : Tape d} {f g : ℕ → ℕ} {a : Arc d}

open Line

def Grains (G : List (Arc d)) (π : Price d) (i j : Fin d) (p q B : ℕ) :=
  ∀ u b, Walk (unpaid π G) b u b → u.length ≤ B →
    ∃ r : ℕ, 0 < r ∧ r ≤ p ∧ axes i j p q (copies u r)

def costBound (p B : ℕ) := B+p*B+p*B

def Sequence (G : List (Arc d)) (π : Price d) (i j : Fin d) (p q K B : ℕ)
    (x y : Config d) :=
  ∃ A : Tape d, A.length ≤ B ∧ A.Valid G π i j p q K x y

theorem fixed_path (π : Price d) (i j : Fin d) (p q : ℕ)
    (hw : Run G x w y) (hv : BoundUpdates G b)
    (hb : dataSize b ≤ K) (hl : w.length ≤ b) :
    Sequence G π i j p q K 1 x y := by
  have hs : shape G x.pc y.pc b w [] [] :=
    ⟨by simpa using hl,y.pc,hw.walk,.nil _,.nil _⟩
  exact ⟨_,le_rfl,single (n := 0) (s := 0) hs hv hb (by simpa [copies_succ] using hw)
    ⟨0,.nil _⟩ (by simp)⟩

theorem divide (h : Grains G π i j p q L)
    (hs : shape (unpaid π G) x.pc y.pc b u c v)
    (hw : Run (unpaid π G) x (u ++ copies c n ++ v) y) (hl : b ≤ L)
    (hv : BoundUpdates G (costBound p L)) (hb : dataSize (costBound p L) ≤ K) :
    Sequence G π i j p q K 1 x y := by
  obtain ⟨h₁,t,hu,hc,hv'⟩ := hs
  have h₂ : c.length ≤ L := by omega
  obtain ⟨r,hr,hr',s,h₃⟩ := h _ _ hc h₂
  let m := n%r
  have hm : m < r := Nat.mod_lt n hr
  have hn : n = m+(n/r)*r := by rw [mul_comm];exact (Nat.mod_add_div n r).symm
  have hu' := hu.append (hc.copies m)
  have h₄ := Nat.mul_le_mul (hm.le.trans hr') h₂
  have h₅ := Nat.mul_le_mul hr' h₂
  have hg := π.free_subset G
  have hw' := hw.mono hg
  rw [hn,Travel.copies_add,← Travel.copies_mul,← List.append_assoc] at hw'
  cases he : n/r with
  | zero =>
    rw [he,copies_zero,List.append_nil] at hw'
    apply fixed_path _ _ _ _ _ hw' hv hb
    rw [List.length_append,List.length_append,copies_length,costBound]
    omega
  | succ k =>
    rw [he] at hw'
    have hs : shape G x.pc y.pc (costBound p L) (u++copies c m) (copies c r) v := by
      refine ⟨?_,t,hu'.mono hg,(hc.copies r).mono hg,hv'.mono hg⟩
      rw [List.length_append,copies_length,copies_length,costBound];omega
    exact ⟨_,le_rfl,single hs hv hb hw' ⟨t,hc.copies r⟩ h₃⟩

end VASS.Ordinary.Raw.Reward.Layers.Tape
