import Proofs.Upper.Scheme.Route

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}

open Chain

theorem Line.shape.weaken (h : Line.shape G p q m u c v) (he : m ≤ B) :
    Line.shape G p q B u c v := ⟨h.1.trans he,h.2⟩

theorem Scheme.fixed (h : Scheme G x y m) (hm : m ≤ b) (hv : BoundUpdates G b)
    (hd : d ≤ B) (hb : Line.dataSize b ≤ B) :
    ∃ (s : Chain d) (A : Model d), s.Represents G x y ∧ s.size ≤ m ∧ ∀ T, A.Valid s B T := by
  classical
  have hB : 0 < B := by unfold Line.dataSize at hb;omega
  induction h with
  | @power x y u c v l n hs hw =>
    let J : Journey d := ⟨G,u ++ copies c n ++ v,x,y⟩
    obtain ⟨P,hP⟩ := Line.power_plain (J := J) (hs.weaken (by omega : l ≤ b)) hv hb hw
    obtain ⟨k,he⟩ := hP.holds
    refine ⟨visit J,_,⟨rfl,rfl,?_,fun _ _ _ h => h⟩,?_,fun _ => Local.plain hB hd hP he⟩
    · intro i hi
      rw [above,if_neg (not_le.mpr hi)]
    · rw [size];omega
  | join _ _ ih jh =>
    obtain ⟨s,A,hs,hm,hA⟩ := ih (by omega)
    obtain ⟨r,C,hr,hn,hC⟩ := jh (by omega)
    exact ⟨_,_,Chain.bind hs hr,Nat.add_le_add hm hn,fun T => Model.combine (hA T) (hC T)
      (hs.last.trans hr.first.symm) hB⟩

theorem Scheme.encode (h : Scheme G x y m) (hm : m ≤ b) (hv : BoundUpdates G b)
    (hd : d ≤ B) (hb : Line.dataSize b ≤ B) (T : ℕ) :
    ∃ (s : Chain d) (A : Model d), s.Represents G x y ∧ s.size ≤ m ∧ A.Valid s B T := by
  obtain ⟨s,A,hs,hn,hA⟩ := h.fixed hm hv hd hb
  exact ⟨s,A,hs,hn,hA T⟩

theorem collapse {s : Chain d} {A : Model d} (h : A.Valid s B T)
    (hr : s.Represents J.graph J.start J.finish) (hm : B*s.size ≤ M) :
    A.Valid (visit J) M T := by
  have he : B ≤ M := (Nat.le_mul_of_pos_right _ (positive s)).trans hm
  have hh : 5*B*s.size ≤ 5*M*(visit J).size := by
    rw [size,mul_one,mul_assoc]
    exact Nat.mul_le_mul_left _ hm
  refine ⟨h.cols.trans hh,h.rows.trans hh,fun i j => (h.coeff i j).trans he,
    fun j => (h.rhs j).trans he,h.start.trans hr.first,h.finish.trans hr.last,?_⟩
  intro v t ht hs hv hg
  have ha := h.restore v t ht hs hv (fun i hi => (Nat.mul_le_mul_left _ he).trans (hg i hi))
  apply hr.project
  apply Exec.weaken ha
  rw [size,mul_one]
  calc
    _ = (B*s.size)*t*t := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)

end VASS.Ordinary.Raw
